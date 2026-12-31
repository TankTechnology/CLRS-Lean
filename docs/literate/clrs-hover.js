/* Keep Verso's Lean documentation available without constructing a tooltip per token. */
(() => {
  const bucketSize = Number(document.currentScript.dataset.bucketSize);
  const buckets = new Map();
  let pending, timer, visible;
  let highlighted = [];
  let runtime;

  const TOKEN_CLASSES = ['var', 'keyword', 'punctuation bracket', 'literal number',
    'built-in delim', 'punctuation separator', 'const', 'const anon-ctor'];
  // The static chapter already contains every code character, ID and link.
  // Rebuild only anonymous token spans as their boxes approach the viewport.
  function highlight(code) {
    // Preserve a browser Find match or text selection across a jump.
    const selection = window.getSelection();
    if (selection?.rangeCount && !selection.isCollapsed && selection.containsNode(code, true)) return;
    const tokens = JSON.parse(code.dataset.clrsTokens);
    let offset = 0, next = 0, previous = 0;
    const edits = [];
    for (const node of code.childNodes) {
      if (node.nodeType !== Node.TEXT_NODE) continue;
      const text = node.data, end = offset + text.length;
      let cursor = 0;
      const fragment = document.createDocumentFragment();
      while (next < tokens.length && previous + tokens[next][0] < end) {
        const [gap, width, kind, key, hover] = tokens[next++];
        const start = previous + gap;
        const from = start - offset;
        previous = start + width;
        // A browser extension may already have rewritten this text.
        if (from < cursor || start + width > end) return;
        if (cursor < from) fragment.append(text.slice(cursor, from));
        const span = document.createElement('span');
        span.className = (typeof kind === 'number' ? TOKEN_CLASSES[kind] : kind) + ' token';
        if (key != null) span.dataset.binding = typeof key === 'number' ? 'k:' + key : key;
        if (hover != null) span.dataset.versoHover = hover;
        cursor = from + width;
        span.textContent = text.slice(from, cursor);
        fragment.append(span);
      }
      if (cursor) {
        if (cursor < text.length) fragment.append(text.slice(cursor));
        edits.push([node, fragment]);
      }
      offset = end;
    }
    if (next !== tokens.length) return;
    for (const [node, fragment] of edits) node.replaceWith(fragment);
    code.removeAttribute('data-clrs-tokens');
  }

  function highlightBox(box) {
    for (const code of box.querySelectorAll('[data-clrs-tokens]')) highlight(code);
  }

  if (document.querySelector('[data-clrs-tokens]')) {
    // Verso's search highlighter subsequently splits text nodes.
    if (!window.IntersectionObserver || new URLSearchParams(location.search).has('terms')) {
      highlightBox(document);
    } else {
      const observer = new IntersectionObserver(entries => {
        for (const entry of entries) {
          if (!entry.isIntersecting) continue;
          observer.unobserve(entry.target);
          highlightBox(entry.target);
        }
      }, {rootMargin: '700px 0px'});
      for (const box of document.querySelectorAll('.code-box')) observer.observe(box);
      // A jump or a fast pointer can reach a box before the observer callback.
      document.addEventListener('pointerover', event => {
        const box = event.target.closest('.code-box');
        if (box && !box.contains(event.relatedTarget)) highlightBox(box);
      });
      document.addEventListener('focusin', event => {
        const box = event.target.closest('.code-box');
        if (box) highlightBox(box);
      });
    }
  }

  function loadRuntime() {
    if (window.tippy) return Promise.resolve(true);
    runtime ??= new Promise(resolve => {
      const script = document.createElement('script');
      script.src = '-clrs-hover/runtime.js';
      script.onload = script.onerror = () => {
        script.remove();
        if (!window.tippy) runtime = undefined;
        resolve(Boolean(window.tippy));
      };
      document.head.append(script);
    });
    return runtime;
  }

  function loadBucket(id) {
    const key = Math.floor(Number(id) / bucketSize);
    if (!buckets.has(key)) {
      const request = fetch(`-clrs-hover/${key}.json`).then(response => {
        if (!response.ok) throw new Error(response.statusText);
        return response.json();
      }).catch(error => {
        if (buckets.get(key) === request) buckets.delete(key);
        throw error;
      });
      buckets.set(key, request);
      if (buckets.size > 12) buckets.delete(buckets.keys().next().value);
    }
    return buckets.get(key);
  }

  async function contentFor(target) {
    const ready = loadRuntime();
    const content = document.createElement('span');
    content.className = 'hl lean';
    const id = target.dataset.versoHover;
    let info = target.querySelector('.hover-info')?.cloneNode(true);
    if (id !== undefined) {
      info = document.createElement('span');
      info.className = 'hover-info';
      try {
        const html = (await loadBucket(id))[id];
        if (!html) return;
        info.innerHTML = html;
      } catch {
        info.textContent = 'Documentation unavailable. Hover again to retry.';
      }
    }
    if (!info) return;
    info.style.display = 'block';
    content.append(info);
    if (!(await ready)) return;
    if (window.marked) {
      for (const code of info.querySelectorAll('code.docstring, pre.docstring')) {
        const prose = document.createElement('div');
        prose.className = 'docstring';
        prose.innerHTML = marked.parse(code.textContent);
        code.replaceWith(prose);
      }
    }
    const links = target.parentElement.dataset.versoLinks;
    if (links) {
      const list = document.createElement('ul');
      list.className = 'extra-doc-links';
      for (const entry of JSON.parse(links)) {
        const item = document.createElement('li');
        const link = document.createElement('a');
        link.href = entry.href;
        link.title = entry.long;
        link.textContent = entry.short;
        item.append(link);
        list.append(item);
      }
      content.append(list);
    }
    return content;
  }

  function cancel() {
    clearTimeout(timer);
    pending = null;
  }

  function enter(event) {
    const node = event.target;
    if (!node.closest('.hl.lean') || node.closest('[data-tippy-root]')) return;
    // Keyboard focus lands on the link surrounding a token. Whitespace in
    // a code block should never highlight its first declaration.
    const link = node.closest('a');
    const token = node.closest('.token[data-binding]') || link?.querySelector('.token[data-binding]');
    if (token?.dataset.binding) {
      const scope = token.closest('.code-box, .hl.lean.inline') || token.closest('.hl.lean');
      highlighted = scope.querySelectorAll(`.token[data-binding="${CSS.escape(token.dataset.binding)}"]`);
      for (const item of highlighted) item.classList.add('binding-hl');
    }
    const target = node.closest('.has-info') || node.closest('[data-verso-hover]') ||
      link?.querySelector('[data-verso-hover]');
    if (!target || target === visible?.reference) return;
    cancel();
    const request = pending = { target };
    timer = setTimeout(async () => {
      const content = await contentFor(target);
      if (pending !== request || !content) return;
      visible?.destroy();
      const theme = target.matches('.warning') ? 'warning message' :
        target.matches('.error') ? 'error message' :
        target.matches('.information') ? 'info message' : 'lean';
      visible = tippy(target, {
        theme, content, trigger: 'manual', interactive: true, appendTo: () => document.body,
        maxWidth: 'min(44rem, 94vw)', duration: [100, 0],
        onHidden(instance) {
          if (visible === instance) visible = null;
          instance.destroy();
        }
      });
      visible.show();
    }, 120);
  }

  function leave(event) {
    for (const item of highlighted) item.classList.remove('binding-hl');
    highlighted = [];
    const target = pending?.target;
    if (!target || target.contains(event.relatedTarget)) return;
    cancel();
    if (visible?.reference === target) {
      if (event.type === 'mouseout') visible.hideWithInteractivity(event);
      else visible.hide();
    }
  }

  document.addEventListener('mouseover', enter);
  document.addEventListener('mouseout', leave);
  document.addEventListener('focusin', enter);
  document.addEventListener('focusout', leave);
  document.addEventListener('keydown', event => {
    if (event.key === 'Escape') {
      cancel();
      visible?.hide();
    }
  });
})();
