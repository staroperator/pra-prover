'use strict';

// The page shows one declaration, chosen by the address: `#specification=NAME`,
// `#dependencies=NAME` or `#uses=NAME`. Each view is a list, or a graph with `&view=graph`.
// `declaration-dependencies-data.js` lists every declaration after the declarations it
// mentions, so a larger position never comes first.
const root = document.querySelector('#declaration-graph');
const modules = window.praDeclarationGraph.modules;
const declarations = window.praDeclarationGraph.declarations.map(
  ([name, theorem, module, uses, proofUses, signature, doc], index) =>
    ({ index, name, theorem: Boolean(theorem), module, uses, proofUses, signature, doc }));
const byName = new Map(declarations.map(d => [d.name, d]));
// `usedBy` lists the declarations whose statement or body mentions a declaration, and
// `provedWith` the theorems that mention it only in their proof.
const usedBy = declarations.map(() => []);
const provedWith = declarations.map(() => []);
for (const d of declarations) {
  for (const used of d.uses) usedBy[used].push(d.index);
  for (const used of d.proofUses) provedWith[used].push(d.index);
}
const modes = ['specification', 'dependencies', 'uses'];
const svgNS = 'http://www.w3.org/2000/svg';

function element(tag, className, text) {
  const result = document.createElement(tag);
  if (className) result.className = className;
  if (text) result.textContent = text;
  return result;
}

function svgElement(tag, attributes) {
  const result = document.createElementNS(svgNS, tag);
  for (const [key, value] of Object.entries(attributes || {})) result.setAttribute(key, value);
  return result;
}

// The view shown now: one of `modes`, or `null` before a declaration is chosen; and whether
// it is shown as a graph instead of a list.
let current = null;
let graphShown = false;

// The address of a view. Links within the page keep the list or the graph shown now.
function address(mode, name, graph = graphShown) {
  const params = new URLSearchParams([[mode, name]]);
  if (graph) params.set('view', 'graph');
  return '#' + params;
}

function anchor(href, text, className) {
  const result = element('a', className, text);
  result.href = href;
  return result;
}

const modulePage = module => encodeURIComponent(modules[module]) + '.html';
const documentation = d => modulePage(d.module) + '#' + encodeURIComponent('d-' + d.name);
const kindClass = d => d.theorem ? 'theorem' : 'function';
const plural = (count, noun) => count + ' ' + noun + (count === 1 ? '' : 's');

// The address of `d` in the view shown now, so that a click on a name stays in that view.
// A definition has no specification view and opens in its dependencies.
function sameView(d) {
  const mode = current || (d.theorem ? 'specification' : 'dependencies');
  return address(mode === 'specification' && !d.theorem ? 'dependencies' : mode, d.name);
}

// Links from one declaration to the views of this page and to its module page.
function viewLinks(d) {
  const links = element('span', 'decl-links');
  for (const mode of modes) {
    if (mode === 'specification' && !d.theorem) continue;
    links.append(anchor(address(mode, d.name), mode));
  }
  links.append(anchor(documentation(d), 'documentation'));
  return links;
}

// Theorem statements and definition bodies are large, so each module keeps its own in the file
// `MODULE.code.js`, loaded when one of its declarations is first shown. Its address carries a
// version number from the data file, so a browser reloads it when it changes. The file stores, by
// the position of the declaration, a list of plain text and, for each reference, its text with
// the position of the declaration it names. For a definition body too long for the file, a
// number in place of the list is its length.
const codeLoads = new Map();
function moduleCode(module) {
  if (!codeLoads.has(module)) {
    codeLoads.set(module, new Promise((resolve, reject) => {
      const script = element('script');
      script.src = encodeURIComponent(modules[module]) + '.code.js?v=' +
        window.praDeclarationGraph.codeVersions[module];
      script.onload = () => resolve(window.praDeclarationCode[module]);
      script.onerror = () => { codeLoads.delete(module); reject(); };
      document.head.append(script);
    }));
  }
  return codeLoads.get(module);
}

// Fill `parent` with the text that `MODULE.code.js` holds for `d`. A reference opens the
// declaration it names in the view shown now. `tooLong` handles the length of a long body.
function showCode(parent, d, tooLong) {
  moduleCode(d.module).then(code => {
    const parts = code[d.index];
    if (!Array.isArray(parts)) return tooLong(parts);
    for (const part of parts) {
      parent.append(typeof part === 'string' ? part :
        anchor(sameView(declarations[part[1]]), part[0]));
    }
  }, () => {
    const note = element('span', 'muted', ' The text could not be loaded. ');
    note.append(anchor(documentation(d), 'Read it on its module page'), '.');
    parent.append(note);
  });
}

// The folded body of a definition, as on a module page.
function definitionBody(d) {
  const details = element('details', 'definition');
  details.append(element('summary', '', 'Definition'));
  details.addEventListener('toggle', () => {
    if (details.childElementCount > 1) return;
    const body = element('div', 'definition-body');
    details.append(body);
    showCode(body, d, length => {
      const note = element('p', 'muted', 'This definition is ' + length.toLocaleString() +
        ' characters long. ');
      note.append(anchor(documentation(d), 'Read it on its module page'), '.');
      body.replaceWith(note);
    });
  });
  return details;
}

// A declaration laid out as on a module page: keyword, name, signature, docstring and, for a
// definition, the folded body.
function card(d, links) {
  const section = element('section', 'declaration ' + kindClass(d));
  const header = element('div', 'decl-header');
  const name = element('span', 'decl-name');
  name.append(anchor(sameView(d), d.name));
  header.append(links, element('span', 'decl-kind', d.theorem ? 'theorem' : 'def'), ' ', name);
  if (d.theorem) {
    const statement = element('span');
    header.append(statement);
    showCode(statement, d);
  } else if (d.signature) header.append(' ' + d.signature);
  section.append(header);
  if (d.doc) {
    const doc = element('div', 'doc');
    doc.innerHTML = d.doc;
    section.append(doc);
  }
  if (!d.theorem) section.append(definitionBody(d));
  return section;
}

// Declarations under the heading of their module, modules in dependency order.
// A long list starts with its modules closed, and a module fills in when it is opened.
function moduleGroups(indices) {
  const container = element('div', 'module-groups');
  const groups = new Map();
  for (const index of indices) {
    const module = declarations[index].module;
    if (!groups.has(module)) groups.set(module, []);
    groups.get(module).push(index);
  }
  for (const [module, members] of groups) {
    const details = element('details', 'module-group');
    const summary = element('summary');
    summary.append(modules[module], element('span', 'muted', ' (' + members.length + ')'));
    const list = element('ul', 'declaration-rows');
    const fill = () => {
      if (list.childElementCount) return;
      for (const index of members) {
        const d = declarations[index];
        const row = element('li', kindClass(d));
        row.append(anchor(sameView(d), d.name, 'row-name'), viewLinks(d));
        list.append(row);
      }
    };
    details.open = indices.length <= 150;
    if (details.open) fill();
    details.addEventListener('toggle', fill);
    details.append(summary, list);
    container.append(details);
  }
  return container;
}

function group(parent, title, indices) {
  if (!indices.length) return;
  parent.append(element('h3', '', title + ' (' + indices.length + ')'), moduleGroups(indices));
}

// The switch between the list and the graph of one view.
function layoutToggle(mode, d) {
  const toggle = element('nav', 'view-toggle');
  toggle.setAttribute('aria-label', 'Layout');
  for (const graph of [false, true]) {
    const link = anchor(address(mode, d.name, graph), graph ? 'Graph' : 'List');
    if (graph === graphShown) link.setAttribute('aria-current', 'true');
    toggle.append(link);
  }
  return toggle;
}

// Everything a declaration mentions, in its statement or body and in its proof.
const mentions = index => [...declarations[index].uses, ...declarations[index].proofUses];
const ascending = indices => [...indices].sort((a, b) => a - b);

function dependenciesView(d) {
  const view = element('div');
  if (!d.uses.length && !d.proofUses.length) {
    view.append(element('p', 'muted', 'It mentions no other declaration.'));
    return view;
  }
  view.append(layoutToggle('dependencies', d));
  if (graphShown) {
    view.append(graph(d, [...ascending(mentions(d.index)), d.index], mentions, new Set(d.uses),
      'mentioned in the statement'));
  } else if (d.theorem) {
    group(view, 'Definitions in the statement', d.uses);
    group(view, 'Theorems used by the proof', d.proofUses.filter(i => declarations[i].theorem));
    group(view, 'Definitions that appear only in the proof',
      d.proofUses.filter(i => !declarations[i].theorem));
  } else {
    group(view, 'Definitions in the body', d.uses);
  }
  return view;
}

function usesView(d) {
  const view = element('div');
  const users = usedBy[d.index];
  if (!users.length && !provedWith[d.index].length) {
    view.append(element('p', 'muted', 'No other declaration mentions it.'));
    return view;
  }
  view.append(layoutToggle('uses', d));
  if (graphShown) {
    view.append(graph(d, [d.index, ...ascending([...users, ...provedWith[d.index]])], mentions,
      new Set(users), 'mentions it in its statement or body'));
    return view;
  }
  group(view, 'Definitions whose body mentions it', users.filter(i => !declarations[i].theorem));
  group(view, 'Theorems whose statement mentions it', users.filter(i => declarations[i].theorem));
  group(view, d.theorem ? 'Theorems whose proof uses it' :
    'Theorems that mention it only in their proof', provedWith[d.index]);
  return view;
}

// The definitions a declaration is built from: those it mentions, those they mention, and so
// on, in dependency order.
function closure(d) {
  const seen = new Set();
  const pending = [...d.uses];
  while (pending.length) {
    const index = pending.pop();
    if (seen.has(index)) continue;
    seen.add(index);
    pending.push(...declarations[index].uses);
  }
  return [...seen].sort((a, b) => a - b);
}

// Drop each mention that a longer chain of mentions already implies: if `A` mentions `B` and
// `C`, and `B` mentions `C`, the arrow from `C` to `A` is left out. `nodes` is in dependency
// order, `mentioned(index)` lists what a declaration mentions, and only mentions among `nodes`
// count. `reach[k]` marks everything `nodes[k]` is built from.
function essentialUses(nodes, mentioned) {
  const local = new Map(nodes.map((index, k) => [index, k]));
  const words = Math.ceil(nodes.length / 32);
  const reach = [];
  const kept = new Map();
  nodes.forEach((index, k) => {
    const uses = mentioned(index).filter(used => local.get(used) < k);
    const indirect = new Uint32Array(words);
    for (const used of uses) {
      const below = reach[local.get(used)];
      for (let w = 0; w < words; w++) indirect[w] |= below[w];
    }
    kept.set(index, uses.filter(used => {
      const j = local.get(used);
      return !(indirect[j >>> 5] >>> (j & 31) & 1);
    }));
    for (const used of uses) {
      const j = local.get(used);
      indirect[j >>> 5] |= 1 << (j & 31);
    }
    reach.push(indirect);
  });
  return kept;
}

const nodeHeight = 24, nodeGap = 8, lineGap = 5, columnGap = 64, padding = 20;

// Positions for a drawing in columns. Each declaration is in a column left of everything that
// mentions it. A declaration mentioned several columns away sends one line through the columns
// between, and the declarations that mention it branch off that line.
function layout(nodes, kept, measure) {
  const users = new Map(nodes.map(index => [index, []]));
  for (const [index, uses] of kept) for (const used of uses) users.get(used).push(index);
  // `depth` counts columns from the right. Start with every declaration as far right as its
  // users allow, then move a declaration left, next to what it uses, when that shortens more
  // lines than it lengthens. Columns left empty by the moves are closed up.
  const depth = new Map();
  for (const index of [...nodes].reverse()) {
    depth.set(index, Math.max(-1, ...users.get(index).map(user => depth.get(user))) + 1);
  }
  for (const index of nodes) {
    const uses = kept.get(index);
    if (uses.length <= users.get(index).length) continue;
    depth.set(index, Math.min(...uses.map(used => depth.get(used))) - 1);
  }
  const occupied = new Map(ascending(new Set(depth.values())).map((value, k) => [value, k]));
  for (const [index, value] of depth) depth.set(index, occupied.get(value));
  const columns = [];
  const column = k => columns[k] || (columns[k] = []);
  const items = new Map();
  for (const index of nodes) {
    const item = { index, depth: depth.get(index), left: [], right: [], height: nodeHeight };
    items.set(index, item);
    column(item.depth).push(item);
  }
  const links = [];
  const connect = (from, to, owner, served) => {
    from.right.push(to);
    to.left.push(from);
    links.push({ from, to, owner, served });
  };
  for (const index of nodes) {
    const served = users.get(index).map(user => items.get(user));
    if (!served.length) continue;
    const source = items.get(index);
    const nearest = Math.min(...served.map(user => user.depth));
    // `through[k]` is the point where the line from `index` crosses column `k`.
    const through = new Map([[source.depth, source]]);
    for (let k = source.depth - 1; k > nearest; k--) {
      const point = { owner: index, depth: k, left: [], right: [], height: 0 };
      column(k).push(point);
      connect(through.get(k + 1), point, index, served.filter(user => user.depth < k));
      through.set(k, point);
    }
    for (const user of served) connect(through.get(user.depth + 1), user, index, [user]);
  }

  // Order each column by the average place of its neighbors in the column beside it.
  const place = new Map();
  const number = list => list.forEach((item, i) => place.set(item, i));
  for (const list of columns) {
    list.sort((a, b) => (a.owner ?? a.index) - (b.owner ?? b.index));
    number(list);
  }
  const mean = list => list.reduce((sum, item) => sum + place.get(item), 0) / list.length;
  for (let round = 0; round < 24; round++) {
    const leftward = round % 2 === 0;
    for (let step = 1; step < columns.length; step++) {
      const list = columns[leftward ? step : columns.length - 1 - step];
      const key = new Map(list.map(item => {
        const beside = leftward ? item.right : item.left;
        return [item, beside.length ? mean(beside) : place.get(item)];
      }));
      list.sort((a, b) => key.get(a) - key.get(b));
      number(list);
    }
  }

  // Vertical places: move each item toward the average height of its neighbors, keeping the
  // order and the spacing within its column.
  const spacing = (a, b) => (a.height + b.height) / 2 + (a.height || b.height ? nodeGap : lineGap);
  for (const list of columns) {
    let y = 0;
    list.forEach((item, i) => {
      if (i) y += spacing(list[i - 1], item);
      item.y = y;
    });
  }
  const settle = (list, wanted) => {
    // Closest places to `wanted` that respect the spacing: merge neighbors that would overlap
    // into blocks and give each block its average.
    const blocks = [];
    let offset = 0;
    list.forEach((item, i) => {
      if (i) offset += spacing(list[i - 1], item);
      blocks.push({ sum: wanted[i] - offset, count: 1 });
      while (blocks.length > 1) {
        const last = blocks[blocks.length - 1], before = blocks[blocks.length - 2];
        if (before.sum / before.count <= last.sum / last.count) break;
        before.sum += last.sum;
        before.count += last.count;
        blocks.pop();
      }
    });
    let i = 0;
    offset = 0;
    for (const block of blocks) {
      for (let n = 0; n < block.count; n++, i++) {
        if (i) offset += spacing(list[i - 1], list[i]);
        list[i].y = block.sum / block.count + offset;
      }
    }
  };
  for (let round = 0; round < 16; round++) {
    const order = round % 2 === 0 ? columns : [...columns].reverse();
    for (const list of order) {
      settle(list, list.map(item => {
        const beside = round < 2 ? (round === 0 ? item.right : item.left) :
          [...item.left, ...item.right];
        if (!beside.length) return item.y;
        // A line keeps straight on rather than following its branches.
        let sum = 0, weight = 0;
        for (const other of beside) {
          const w = item.height || other.height ? 1 : 4;
          sum += w * other.y;
          weight += w;
        }
        return sum / weight;
      }));
    }
  }
  let low = Infinity, high = -Infinity;
  for (const list of columns) {
    for (const item of list) {
      low = Math.min(low, item.y - item.height / 2);
      high = Math.max(high, item.y + item.height / 2);
    }
  }
  let x = padding;
  for (let k = columns.length - 1; k >= 0; k--) {
    const width = Math.max(12, ...columns[k].filter(item => item.height)
      .map(item => measure(label(declarations[item.index]).join('')) + 22));
    for (const item of columns[k]) {
      item.x = x;
      item.y += padding - low;
      item.width = width;
    }
    x += width + columnGap;
  }
  return { items, links, width: x - columnGap + padding, height: high - low + 2 * padding };
}

// A name as shown in a node: its namespace, shortened when the name is long, and its last part.
function label(d) {
  const cut = d.name.lastIndexOf('.') + 1;
  let namespace = d.name.slice(0, cut);
  const last = d.name.slice(cut);
  if (d.name.length > 44 && namespace.length > 4) {
    const room = Math.max(3, 43 - last.length);
    namespace = '…' + namespace.slice(Math.max(0, namespace.length - room));
  }
  return [namespace, last];
}

// A drawing of `nodes`, which are in dependency order and include `d`, with an arrow for each
// mention among them that `essentialUses` keeps. Boxes in `heavy` get a heavy border, and
// `heavyNote` in their tooltip says why, unless that would mark every box or none.
function graph(d, nodes, mentioned, heavy, heavyNote) {
  const view = element('div', 'drawing-view');
  const kept = essentialUses(nodes, mentioned);
  const context = document.createElement('canvas').getContext('2d');
  context.font = '12px ' + getComputedStyle(root).getPropertyValue('--font-mono');
  const drawing = layout(nodes, kept, text => context.measureText(text).width);

  const viewport = element('div', 'graph-viewport');
  const svg = svgElement('svg', {
    viewBox: '0 0 ' + drawing.width + ' ' + drawing.height, role: 'group',
    'aria-label': 'Declarations around ' + d.name,
  });
  svg.classList.add('drawing');
  const defs = svgElement('defs');
  const marker = svgElement('marker', { id: 'drawing-arrow', viewBox: '0 0 8 8', refX: 7,
    refY: 4, markerWidth: 6, markerHeight: 6, orient: 'auto' });
  marker.append(svgElement('path', { d: 'M1 1L7 4L1 7' }));
  defs.append(marker);
  svg.append(defs);
  const lines = svgElement('g', { class: 'drawing-lines' });
  const boxes = svgElement('g');
  svg.append(lines, boxes);

  // `incident` lists, for each declaration, the lines that lead to it or away from it.
  const incident = new Map(nodes.map(index => [index, []]));
  for (const link of drawing.links) {
    const { from, to } = link;
    const start = from.x + from.width, end = to.x - (to.height ? 3 : 0);
    const middle = (start + to.x) / 2;
    let path = from.height ? 'M' + start + ' ' + from.y : 'M' + from.x + ' ' + from.y + 'H' + start;
    path += 'C' + middle + ' ' + from.y + ' ' + middle + ' ' + to.y + ' ' + end + ' ' + to.y;
    const line = svgElement('path', { d: path });
    if (to.height) line.setAttribute('marker-end', 'url(#drawing-arrow)');
    lines.append(line);
    incident.get(link.owner).push(line);
    for (const user of link.served) incident.get(user.index).push(line);
  }
  const marked = nodes.filter(index => heavy.has(index));
  const mark = marked.length && marked.length < nodes.length - 1;
  const groups = new Map();
  for (const index of nodes) {
    const item = drawing.items.get(index);
    const declaration = declarations[index];
    const node = svgElement('g', {
      class: 'drawing-node ' + kindClass(declaration) +
        (mark && heavy.has(index) ? ' heavy' : '') + (index === d.index ? ' studied' : ''),
      transform: 'translate(' + item.x + ' ' + (item.y - nodeHeight / 2) + ')',
      tabindex: 0, role: 'button', 'aria-label': declaration.name,
    });
    const title = svgElement('title');
    title.textContent = declaration.name + ' · ' + modules[declaration.module] +
      (mark && heavy.has(index) ? ' · ' + heavyNote : '');
    const [namespace, last] = label(declaration);
    const text = svgElement('text', { x: 13, y: 16 });
    const prefix = svgElement('tspan', { class: 'namespace' });
    prefix.textContent = namespace;
    text.append(prefix, last);
    node.append(title,
      svgElement('rect', { class: 'box', width: item.width, height: nodeHeight, rx: 4 }),
      svgElement('rect', { class: 'kind', width: 5, height: nodeHeight, rx: 2 }), text);
    node.dataset.index = index;
    boxes.append(node);
    groups.set(index, node);
  }
  // The mentions among the boxes, including those without an arrow, in both directions.
  const inside = new Map(nodes.map(index =>
    [index, ascending(mentioned(index).filter(used => groups.has(used)))]));
  const insideUsers = new Map(nodes.map(index => [index, []]));
  for (const [index, uses] of inside) for (const used of uses) insideUsers.get(used).push(index);

  const detail = element('div', 'drawing-detail');
  const emphasize = (index, className) => {
    for (const line of lines.querySelectorAll('.' + className)) line.classList.remove(className);
    if (index !== null) for (const line of incident.get(index)) line.classList.add(className);
  };
  let selected = null;
  const reveal = index => {
    const item = drawing.items.get(index);
    viewport.scrollTo({
      left: item.x * zoom - (viewport.clientWidth - item.width * zoom) / 2,
      top: item.y * zoom - viewport.clientHeight / 2,
    });
  };
  const chips = (title, indices) => {
    const row = element('p', 'drawing-related');
    row.append(element('span', 'muted', title + ' '));
    if (!indices.length) row.append(element('span', 'muted', 'nothing'));
    for (const index of indices) {
      const chip = element('button', '', declarations[index].name);
      chip.type = 'button';
      chip.addEventListener('click', () => { select(index); reveal(index); });
      row.append(chip);
    }
    return row;
  };
  function select(index) {
    selected = index;
    emphasize(index, 'selected');
    const declaration = declarations[index];
    const related = new Set([index, ...inside.get(index), ...insideUsers.get(index)]);
    svg.classList.add('has-selection');
    for (const [other, node] of groups) {
      node.classList.toggle('selected', other === index);
      node.classList.toggle('related', related.has(other));
    }
    detail.replaceChildren(card(declaration, viewLinks(declaration)),
      chips('Mentions directly:', inside.get(index)),
      chips('Mentioned here by:', insideUsers.get(index)));
  }
  const nodeOf = event => event.target.closest?.('.drawing-node');
  svg.addEventListener('click', event => {
    const node = nodeOf(event);
    if (node) select(Number(node.dataset.index));
    else {
      selected = null;
      emphasize(null, 'selected');
      svg.classList.remove('has-selection');
      for (const other of groups.values()) other.classList.remove('selected', 'related');
      detail.replaceChildren();
    }
  });
  svg.addEventListener('keydown', event => {
    const node = nodeOf(event);
    if (!node || (event.key !== 'Enter' && event.key !== ' ')) return;
    event.preventDefault();
    select(Number(node.dataset.index));
  });
  const hover = event => {
    const node = nodeOf(event);
    emphasize(node ? Number(node.dataset.index) : null, 'hovered');
  };
  svg.addEventListener('pointerover', hover);
  svg.addEventListener('pointerleave', () => emphasize(null, 'hovered'));
  svg.addEventListener('focusin', hover);
  svg.addEventListener('focusout', () => emphasize(null, 'hovered'));

  let zoom = 1;
  const setZoom = value => {
    const centerX = (viewport.scrollLeft + viewport.clientWidth / 2) / zoom;
    const centerY = (viewport.scrollTop + viewport.clientHeight / 2) / zoom;
    zoom = Math.min(1.5, Math.max(0.1, value));
    svg.style.width = drawing.width * zoom + 'px';
    svg.style.height = drawing.height * zoom + 'px';
    viewport.scrollLeft = centerX * zoom - viewport.clientWidth / 2;
    viewport.scrollTop = centerY * zoom - viewport.clientHeight / 2;
  };
  const controls = element('div', 'drawing-controls');
  const button = (text, name, action) => {
    const result = element('button', '', text);
    result.type = 'button';
    result.setAttribute('aria-label', name);
    result.addEventListener('click', action);
    controls.append(result);
  };
  button('−', 'Zoom out', () => setZoom(zoom / 1.25));
  button('+', 'Zoom in', () => setZoom(zoom * 1.25));
  button('Fit', 'Fit the whole drawing', () => setZoom(Math.min(1,
    (viewport.clientWidth - 2) / drawing.width, (viewport.clientHeight - 2) / drawing.height)));
  button('Actual size', 'Actual size', () => { setZoom(1); reveal(selected ?? d.index); });
  viewport.append(svg);
  view.append(controls, viewport, detail);
  // Sizes are known only once the drawing is in the page.
  requestAnimationFrame(() => { setZoom(1); reveal(d.index); });
  return view;
}

function specificationList(d, members) {
  const view = element('div', 'specification-list');
  const statement = new Set(d.uses);
  let module = null;
  for (const index of members) {
    const declaration = declarations[index];
    if (declaration.module !== module) {
      module = declaration.module;
      const heading = element('h3');
      heading.append(anchor(modulePage(module), modules[module]));
      view.append(heading);
    }
    const entry = card(declaration, viewLinks(declaration));
    entry.id = 's-' + declaration.name;
    const notes = element('p', 'specification-mentions');
    if (statement.has(index)) notes.append(element('span', 'badge', 'in the statement'));
    if (declaration.uses.length) {
      notes.append(element('span', 'muted', 'Mentions '));
      declaration.uses.forEach((used, i) => {
        if (i) notes.append(', ');
        const jump = element('a', '', declarations[used].name);
        jump.href = '#';
        jump.addEventListener('click', event => {
          event.preventDefault();
          const target = document.getElementById('s-' + declarations[used].name);
          target.scrollIntoView({ block: 'center' });
          target.classList.add('flash');
          setTimeout(() => target.classList.remove('flash'), 1200);
        });
        notes.append(jump);
      });
    }
    if (notes.childNodes.length) entry.append(notes);
    view.append(entry);
  }
  return view;
}

function specificationView(d) {
  const result = element('div');
  const members = closure(d);
  if (!members.length) {
    result.append(element('p', 'muted', 'The statement mentions no definition.'));
    return result;
  }
  const count = new Set(members.map(index => declarations[index].module)).size;
  result.append(element('p', 'muted', plural(members.length, 'definition') + ' from ' +
    plural(count, 'module') + ', ' + d.uses.length + ' in the statement'),
    layoutToggle('specification', d));
  if (graphShown) {
    result.append(graph(d, [...members, d.index], index => declarations[index].uses,
      new Set(d.uses), 'mentioned in the statement'));
  } else result.append(specificationList(d, members));
  return result;
}

// Search by name, ranked like the search of the index page.
function search() {
  const box = element('div', 'declaration-search');
  const input = element('input');
  input.type = 'search';
  input.placeholder = 'Find a declaration, e.g. add_comm';
  input.setAttribute('aria-label', 'Find a declaration');
  const results = element('ul', 'search-results');
  input.addEventListener('input', () => {
    const query = input.value.trim().toLocaleLowerCase();
    results.replaceChildren();
    if (!query) return;
    const matches = declarations.filter(d => d.name.toLocaleLowerCase().includes(query));
    matches.sort((a, b) => (a.name.toLocaleLowerCase() !== query) -
      (b.name.toLocaleLowerCase() !== query) || a.name.length - b.name.length);
    for (const d of matches.slice(0, 40)) {
      const item = element('li', kindClass(d));
      item.append(anchor(sameView(d), d.name, 'row-name'),
        element('small', 'muted', d.theorem ? 'theorem' : 'definition'));
      results.append(item);
    }
    if (!matches.length) results.append(element('li', 'muted', 'No declaration matches.'));
  });
  box.append(input, results);
  return box;
}

function render() {
  const params = new URLSearchParams(location.hash.slice(1));
  let mode = modes.find(m => params.has(m));
  const name = mode && params.get(mode);
  const d = byName.get(name);
  current = null;
  graphShown = params.get('view') === 'graph';
  root.replaceChildren(search());
  if (!mode) {
    document.title = 'Declaration dependencies · PRA Library';
    return;
  }
  if (!d) {
    root.append(element('p', 'muted', 'No declaration is named ' + name + '.'));
    return;
  }
  if (mode === 'specification' && !d.theorem) mode = 'dependencies';
  current = mode;
  document.title = d.name + ' · ' + mode + ' · PRA Library';
  const open = element('span', 'decl-links');
  open.append(anchor(documentation(d), 'documentation'));
  const where = element('p', 'muted');
  where.append('In ', anchor(modulePage(d.module), modules[d.module]));
  const tabs = element('nav', 'view-tabs');
  tabs.setAttribute('aria-label', 'Views of ' + d.name);
  const counts = {
    specification: null,
    dependencies: d.uses.length + d.proofUses.length,
    uses: usedBy[d.index].length + provedWith[d.index].length,
  };
  for (const m of modes) {
    if (m === 'specification' && !d.theorem) continue;
    const count = counts[m] === null ? '' : ' (' + counts[m] + ')';
    const text = m[0].toUpperCase() + m.slice(1) + count;
    const tab = anchor(address(m, d.name), text);
    if (m === mode) tab.setAttribute('aria-current', 'true');
    tabs.append(tab);
  }
  root.append(card(d, open), where, tabs,
    mode === 'specification' ? specificationView(d) :
    mode === 'dependencies' ? dependenciesView(d) : usesView(d));
}

let shown = null;
function show() {
  const previous = shown;
  render();
  // Return to the top for another declaration, and stay in place for another view of it.
  shown = new URLSearchParams(location.hash.slice(1)).values().next().value;
  if (previous !== null && previous !== shown) window.scrollTo(0, 0);
}
window.addEventListener('hashchange', show);
show();
