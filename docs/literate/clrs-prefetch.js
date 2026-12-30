/* One same-origin chapter hint per visit. Keep navigation entirely native. */
(() => {
  const match = location.pathname.match(/\/CLRSLean\/FourthEdition\/Chapter_(\d{2})\/$/);
  if (!match || !/^https?:$/.test(location.protocol)) return;
  const chapter = Number(match[1]);
  const pager = document.querySelector('main[data-clrs-book="chapter"] .clrs-book-pagination');
  const hint = document.createElement('link');
  if (!pager || !hint.relList.supports?.('prefetch') || chapter < 1 || chapter > 35) return;

  function allowed() {
    const connection = navigator.connection;
    return !hint.isConnected && document.visibilityState === 'visible' && navigator.onLine &&
      matchMedia('(min-width: 769px) and (pointer: fine)').matches &&
      !matchMedia('(prefers-reduced-data: reduce)').matches &&
      !connection?.saveData && connection?.type !== 'cellular' &&
      (!connection?.effectiveType || connection.effectiveType === '4g') &&
      (connection?.downlink == null || connection.downlink >= 2);
  }

  let pending;
  function cancel() {
    clearTimeout(pending?.timer);
    pending = null;
  }

  function schedule(link, url, approach = false) {
    if (approach && pending) return;
    cancel();
    if (!allowed()) return;
    const task = pending = { approach };
    const prefetch = () => {
      if (pending !== task || link.href !== url || !allowed()) return;
      hint.rel = 'prefetch';
      hint.href = url;
      document.head.append(hint);
      cancel();
    };
    task.timer = setTimeout(() => {
      if (window.requestIdleCallback) window.requestIdleCallback(prefetch);
      else prefetch();
    }, approach ? 800 : 150);
  }

  document.addEventListener('visibilitychange', cancel);
  window.addEventListener('pagehide', cancel);
  for (const [rel, neighbor] of [['prev', chapter - 1], ['next', chapter + 1]]) {
    const link = pager.querySelector(`a[rel="${rel}"]`);
    if (!link || neighbor < 1 || neighbor > 35) continue;
    const name = 'Chapter_' + String(neighbor).padStart(2, '0');
    const url = new URL(`../${name}/`, location.href).href;
    if (link.href !== url) continue;
    const sidebar = document.querySelector(`.module-tree a[title="CLRSLean.FourthEdition.${name}"]`);
    for (const anchor of [link, sidebar]) {
      if (anchor?.href !== url) continue;
      anchor.addEventListener('pointerenter', event => {
        if (event.pointerType === 'mouse') schedule(anchor, url);
      });
      anchor.addEventListener('focus', () => schedule(anchor, url));
      anchor.addEventListener('pointerleave', cancel);
      anchor.addEventListener('blur', cancel);
    }

    // A reader approaching the next chapter gets a head start even before hovering.
    const reader = pager.closest('.code-content');
    if (rel === 'next' && reader && window.IntersectionObserver) {
      const observer = new IntersectionObserver(([entry]) => {
        if (entry.isIntersecting && reader.scrollTop > 0) schedule(link, url, true);
        else if (pending?.approach) cancel();
      }, { root: reader, rootMargin: '0px 0px 480px' });
      observer.observe(link);
    }
  }
})();
