/* Keep reading independent of both search indexes. Verso mounts the combobox
   immediately, so pasted text and keyboard events still work on a cold load. */
window.clrsAttachSearch = (box, setNames, setIndex, refresh) => {
  let namesReady = false;
  let loadingNames = false;
  let loadingText = false;
  let dismissed = false;
  let timer;
  const status = document.createElement('span');
  status.className = 'clrs-search-status';
  status.setAttribute('role', 'status');
  const active = () => document.activeElement === box && !dismissed && box.textContent.trim();

  function notify(message = '') {
    status.remove();
    if (!active()) return;
    if (!message && loadingText) message = 'Loading full-text search…';
    if (message) {
      status.textContent = message;
      box.parentElement.append(status);
    }
  }

  async function loadNames() {
    if (namesReady || loadingNames) return;
    loadingNames = true;
    try {
      const response = await fetch(new URL('xref.json', document.baseURI));
      if (!response.ok) throw new Error('Search names unavailable');
      setNames(await response.json());
      namesReady = true;
      if (active()) refresh();
    } catch {
      notify('Name search unavailable. Refocus to retry.');
    } finally {
      loadingNames = false;
    }
  }

  function loadText() {
    if (!active() || window.searchIndex || loadingText) return;
    loadingText = true;
    notify();
    const script = document.createElement('script');
    script.src = new URL('-verso-search/searchIndex.js', document.baseURI).href;
    script.onload = script.onerror = () => {
      loadingText = false;
      script.remove();
      if (!window.searchIndex) {
        notify('Full-text search unavailable. Type to retry.');
        return;
      }
      setIndex();
      notify();
      if (active()) refresh();
    };
    document.head.append(script);
  }

  function dismiss() {
    dismissed = true;
    clearTimeout(timer);
    status.remove();
  }

  box.addEventListener('focus', () => {
    dismissed = false;
    loadNames();
    if (active()) timer = setTimeout(loadText, 180);
  });
  // Verso may stop propagation when no candidates are available yet.
  box.addEventListener('input', () => {
    dismissed = false;
    clearTimeout(timer);
    notify();
    if (!active()) return;
    loadNames();
    timer = setTimeout(loadText, 180);
  }, { capture: true });
  box.addEventListener('blur', dismiss);
  box.addEventListener('keydown', event => {
    if (event.key === 'Escape') dismiss();
  }, { capture: true });
};
