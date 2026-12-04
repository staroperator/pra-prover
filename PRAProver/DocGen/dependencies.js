'use strict';

const graph = document.querySelector('#module-graph');
const imports = new Map(Object.entries(JSON.parse(graph.dataset.imports)));
const names = [...imports.keys()].sort();
const importedBy = new Map(names.map(name => [name, []]));
for (const [owner, deps] of imports) {
  for (const dep of deps) importedBy.get(dep).push(owner);
}

// Start at the first namespace containing more than one branch.
const common = (names[0] || '').split('.');
while (common.length && !names.every(name => name.startsWith(common.join('.') + '.'))) common.pop();
const root = common.join('.');
const short = name => root ? name.slice(root.length + 1) : name;

function element(tag, className, text) {
  const result = document.createElement(tag);
  if (className) result.className = className;
  if (text) result.textContent = text;
  return result;
}

function address(kind, name) {
  return '#' + new URLSearchParams([[kind, name]]);
}

function groupView(prefix) {
  const members = names.filter(n => !prefix || n === prefix || n.startsWith(prefix + '.'));
  const groups = new Map();
  const ownerGroup = new Map();
  const groupKey = (name, depth) => name.split('.').slice(0, depth + 1).join('.');
  const depth = prefix ? prefix.split('.').length : 0;
  const totals = new Map();
  for (const name of members) {
    const key = groupKey(name, depth);
    totals.set(key, (totals.get(key) || 0) + 1);
  }
  for (const name of members) {
    let key = groupKey(name, depth);
    // Show the branches of the largest namespace when it covers most of the overview.
    if (prefix === root && totals.get(key) > members.length / 2) key = groupKey(name, depth + 1);
    if (!groups.has(key)) groups.set(key, []);
    groups.get(key).push(name);
    ownerGroup.set(name, key);
  }
  const deps = new Map([...groups.keys()].map(key => [key, new Set()]));
  for (const name of members) {
    const target = ownerGroup.get(name);
    for (const dep of imports.get(name)) {
      const source = ownerGroup.get(dep);
      if (source !== undefined && source !== target) deps.get(target).add(source);
    }
  }

  // Grouping modules can create a cycle between namespaces. Put mutual dependencies in one rank.
  const ancestors = new Map();
  for (const key of groups.keys()) {
    const seen = new Set();
    const pending = [...deps.get(key)];
    while (pending.length) {
      const parent = pending.pop();
      if (seen.has(parent)) continue;
      seen.add(parent);
      pending.push(...deps.get(parent));
    }
    ancestors.set(key, seen);
  }
  const parents = new Map();
  for (const [key, reachable] of ancestors) {
    parents.set(key, [...reachable].filter(p => !ancestors.get(p).has(key)));
  }
  const ranks = new Map();
  const ordered = [...groups.keys()].sort((a, b) => parents.get(a).length - parents.get(b).length);
  const nodes = ordered.map(key => {
    const rank = parents.get(key).reduce((level, p) => Math.max(level, ranks.get(p) + 1), 0);
    ranks.set(key, rank);
    const items = groups.get(key);
    return { key, name: items.length === 1 ? items[0] : key, size: items.length, rank };
  });
  const edges = [];
  for (const [target, sources] of deps) {
    for (const source of [...sources].sort()) {
      // Test each shortcut against the remaining arrows so cycles keep a visible path.
      sources.delete(source);
      const pending = [...sources];
      const seen = new Set([target]);
      while (pending.length && !seen.has(source)) {
        const next = pending.pop();
        if (seen.has(next)) continue;
        seen.add(next);
        for (const dep of deps.get(next)) pending.push(dep);
      }
      if (!seen.has(source)) {
        sources.add(source);
        edges.push([source, target]);
      }
    }
  }
  return { nodes, edges };
}

function moduleView(name) {
  const nodes = [], edges = [];
  for (const dep of imports.get(name)) {
    nodes.push({ key: dep, name: dep, rank: 0, size: 1 });
    edges.push([dep, name]);
  }
  nodes.push({ key: name, name, rank: 1, size: 1 });
  for (const user of importedBy.get(name)) {
    nodes.push({ key: user, name: user, rank: 2, size: 1 });
    edges.push([name, user]);
  }
  return { nodes, edges };
}

const trail = element('nav', 'graph-trail');
trail.setAttribute('aria-label', 'Graph navigation');
const viewport = element('div', 'graph-viewport');
const stage = element('div', 'graph-stage');
const svgNS = 'http://www.w3.org/2000/svg';
const svg = document.createElementNS(svgNS, 'svg');
svg.setAttribute('aria-hidden', 'true');
const footer = element('div', 'graph-footer');
viewport.append(stage);
graph.append(trail, viewport, footer);
let cards = new Map();
let edges = [];

function drawEdges() {
  svg.innerHTML = '<defs><marker id="arrow" viewBox="0 0 8 8" refX="7" refY="4" ' +
    'markerWidth="6" markerHeight="6" orient="auto"><path d="M1 1L7 4L1 7"/></marker></defs>';
  const vertical = getComputedStyle(stage).flexDirection === 'column';
  const origin = stage.getBoundingClientRect();
  const boxes = new Map();
  for (const [key, card] of cards) {
    const r = card.getBoundingClientRect();
    const x = r.left - origin.left, y = r.top - origin.top;
    boxes.set(key, vertical ? { x: y, y: x, w: r.height, h: r.width } :
      { x, y, w: r.width, h: r.height });
  }
  const point = (x, y) => vertical ? y + ' ' + x : x + ' ' + y;
  let lane = 0;
  const longEdges = edges.filter(([from, to]) =>
    cards.get(to).dataset.rank - cards.get(from).dataset.rank > 1).length;
  const margin = Math.min(...Array.from(boxes.values(), b => b.y));
  const breadth = vertical ? stage.clientWidth : stage.clientHeight;
  for (const [source, target] of edges) {
    const a = boxes.get(source), b = boxes.get(target);
    const x = a.x + a.w, y = a.y + a.h / 2, u = b.x - 3, v = b.y + b.h / 2;
    const mid = (x + u) / 2;
    let d;
    if (cards.get(target).dataset.rank - cards.get(source).dataset.rank === 1) {
      d = 'M' + point(x, y) + ' C' + point(mid, y) + ' ' + point(mid, v) + ' ' + point(u, v);
    } else {
      // Route edges spanning several ranks through the margin, clear of intervening cards.
      if (cards.get(source).dataset.rank === cards.get(target).dataset.rank) {
        const rail = Math.max(a.x + a.w, b.x + b.w) + 17;
        d = 'M' + point(x, y) + ' C' + point(rail, y) + ' ' + point(rail, v) + ' ' +
          point(b.x + b.w + 3, v);
      } else {
        const inset = 6 + (margin - 12) * (Math.floor(lane / 2) + 1) /
          (Math.ceil(longEdges / 2) + 1);
        const rail = lane++ % 2 === 0 ? inset : breadth - inset;
        d = 'M' + point(x, y) + ' C' + point(x + 18, y) + ' ' + point(x + 6, rail) + ' ' +
          point(x + 22, rail) + ' L' + point(u - 22, rail) + ' C' + point(u - 6, rail) + ' ' +
          point(u - 18, v) + ' ' + point(u, v);
      }
    }
    const path = document.createElementNS(svgNS, 'path');
    path.dataset.source = source;
    path.dataset.target = target;
    path.setAttribute('d', d);
    path.setAttribute('marker-end', 'url(#arrow)');
    svg.append(path);
  }
}

function render(event) {
  const params = new URLSearchParams(location.hash.slice(1));
  const focus = params.get('module');
  const selected = imports.has(focus) ? focus : null;
  const scope = selected ? selected.split('.').slice(0, -1).join('.') : params.get('group');
  const withinRoot = !root || scope === root || scope?.startsWith(root + '.');
  const prefix = withinRoot && scope && names.some(n => n.startsWith(scope + '.')) ? scope : root;
  const view = selected ? moduleView(selected) : groupView(prefix);
  trail.replaceChildren();
  const home = element('a', 'graph-overview', 'Overview');
  home.href = address('group', root);
  if (!selected && prefix === root) home.setAttribute('aria-current', 'page');
  trail.append(home);
  let parent = root;
  const parts = prefix === root ? [] : short(prefix).split('.');
  for (const part of parts) {
    parent = parent ? parent + '.' + part : part;
    const current = !selected && parent === prefix;
    const crumb = element(current ? 'span' : 'a', '', part);
    if (!current) crumb.href = address('group', parent);
    trail.append(crumb);
  }
  const ranks = new Map();
  cards = new Map();
  stage.replaceChildren(svg);
  view.nodes.sort((a, b) => a.rank - b.rank || a.name.localeCompare(b.name));
  for (const node of view.nodes) {
    if (!ranks.has(node.rank)) {
      const column = element('div', 'graph-rank');
      ranks.set(node.rank, column);
      stage.append(column);
    }
    const full = short(node.name);
    const parts = full.split('.');
    const label = parts.pop();
    const current = selected === node.name;
    const card = element(current ? 'span' : 'a', 'graph-node');
    const isGroup = node.size > 1;
    card.title = node.name;
    card.dataset.key = node.key;
    if (current) {
      card.setAttribute('aria-current', 'true');
      card.tabIndex = -1;
    } else {
      card.href = address(isGroup ? 'group' : 'module', node.name);
      const role = isGroup ? 'Expand namespace' : 'Focus module';
      card.setAttribute('aria-label', role + ' ' + node.name);
    }
    card.dataset.rank = node.rank;
    const namespace = parts.join('.');
    const context = isGroup ? [namespace, node.size + ' modules'].filter(Boolean).join(' · ') :
      namespace;
    if (context) card.append(element('small', '', context));
    card.append(element('strong', '', label));
    ranks.get(node.rank).append(card);
    cards.set(node.key, card);
  }
  edges = view.edges;
  stage.classList.toggle('graph-dense', [...ranks.values()].some(r => r.childElementCount > 3));
  for (const [key, card] of cards) {
    const incoming = edges.filter(([, to]) => to === key).map(([from]) => cards.get(from).title);
    const outgoing = edges.filter(([from]) => from === key).map(([, to]) => cards.get(to).title);
    const description = [];
    if (incoming.length) description.push('Imports: ' + incoming.join(', '));
    if (outgoing.length) description.push('Imported by: ' + outgoing.join(', '));
    card.setAttribute('aria-description', description.join('. '));
  }
  stage.classList.toggle('graph-focused', Boolean(selected));
  footer.replaceChildren();
  if (selected) {
    if (!edges.length) footer.append(element('span', '', 'No imports or importers.'));
    const doc = element('a', '', 'Open module documentation');
    doc.href = encodeURIComponent(selected) + '.html';
    footer.append(doc);
  }
  if (!view.nodes.length) stage.append(element('p', 'muted', 'No documented modules.'));
  drawEdges();
  const active = stage.querySelector('[aria-current]');
  if (event) (active || stage.querySelector('a'))?.focus({ preventScroll: true });
  viewport.scrollTop = active ? active.offsetTop - viewport.clientHeight / 2 : 0;
  viewport.scrollLeft = active ? active.offsetLeft - viewport.clientWidth / 2 : 0;
}

window.addEventListener('hashchange', render);
function highlight(card) {
  for (const path of svg.querySelectorAll('path[data-source]')) {
    path.classList.toggle('graph-incident', card &&
      (path.dataset.source === card.dataset.key || path.dataset.target === card.dataset.key));
  }
}
stage.addEventListener('pointerover', e => highlight(e.target.closest('.graph-node')));
stage.addEventListener('pointerleave', () => highlight(null));
stage.addEventListener('focusin', e => highlight(e.target.closest('.graph-node')));
stage.addEventListener('focusout', () => highlight(null));
new ResizeObserver(drawEdges).observe(stage);
render();
