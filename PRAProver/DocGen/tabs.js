'use strict';

// Each header tab remembers the page last visited under it, with its address after `#`, so a
// click on another tab returns there instead of opening that tab's first page. The tab of the
// page being read keeps its link to the first page. A link that already names a place, such as
// the module graph link of a module page, is left alone. Pages are remembered in
// `localStorage` under the directory of the site; without storage the links stay as written.
(() => {
  const tabs = [...document.querySelectorAll('.site-tabs a[data-tab]')];
  const active = tabs.find(tab => tab.hasAttribute('aria-current'));
  const key = tab => 'pra-docs:' + location.pathname.replace(/[^/]*$/, '') + ':' + tab.dataset.tab;
  const record = () => {
    const page = location.pathname.split('/').pop() || 'index.html';
    try {
      localStorage.setItem(key(active), page + location.search + location.hash);
    } catch {}
  };
  const restore = () => {
    for (const tab of tabs) {
      if (tab === active || tab.getAttribute('href').includes('#')) continue;
      let last = null;
      try {
        last = localStorage.getItem(key(tab));
      } catch {}
      // Only a page of this directory is accepted.
      if (last && /^[\w.%-]+\.html([?#]\S*)?$/.test(last)) tab.href = last;
    }
  };
  if (active) {
    record();
    window.addEventListener('hashchange', record);
  }
  restore();
  // Another window may have moved on since this page was loaded.
  window.addEventListener('pageshow', restore);
  window.addEventListener('focus', restore);
})();
