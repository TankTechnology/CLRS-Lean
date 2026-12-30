/* Chapter navigation stays native. Restore a reading position only on request. */
(() => {
  const path = location.pathname.replace(/index\.html$/, '');
  if (!/\/CLRSLean\/FourthEdition\/Chapter_(?:0[1-9]|[12]\d|3[0-5])\/$/.test(path)) return;
  const chapter = document.querySelector('main[data-clrs-book="chapter"]');
  const reader = chapter?.querySelector('.content-wrapper > .code-content');
  if (!reader) return;

  const contents = new Map(Array.from(reader.querySelectorAll('.clrs-chapter-contents a'),
    link => [link.hash, link]));
  const sections = [];
  for (const link of chapter.querySelectorAll('.page-toc a')) {
    const target = document.getElementById(link.hash.slice(1));
    if (target && reader.contains(target)) {
      sections.push({ target, link, inline: contents.get(link.hash) });
    }
  }
  if (!sections.length) return;

  const bar = document.createElement('span');
  bar.className = 'clrs-reading-progress';
  bar.setAttribute('aria-hidden', 'true');
  chapter.querySelector('.title-bar')?.append(bar);

  // Read geometry only for the short chapter TOC, never for individual proofs.
  // The offset includes both the reader's scroll padding and anchor margin.
  const edge = () => reader.getBoundingClientRect().top + 64;
  function current() {
    const top = edge();
    let index = -1;
    while (sections[index + 1]?.target.getBoundingClientRect().top <= top) index++;
    return index;
  }
  function bounds(index) {
    const start = sections[index].target.getBoundingClientRect().top;
    const end = sections[index + 1]?.target.getBoundingClientRect().top ??
      reader.getBoundingClientRect().top + reader.scrollHeight - reader.scrollTop;
    return { start, height: end - start };
  }

  let active, frame, timer;
  function render() {
    frame = null;
    const range = reader.scrollHeight - reader.clientHeight;
    const fraction = range > 0 ? Math.min(1, Math.max(0, reader.scrollTop / range)) : 0;
    let next = sections[current()];
    if (fraction === 1) {
      // Several short closing headings can share the same final scroll position.
      // Honor the explicitly requested one if it is still visible.
      const anchor = sections.find(section => section.link.hash === location.hash);
      next = anchor && anchor.target.getBoundingClientRect().top >= reader.getBoundingClientRect().top
        ? anchor : sections[sections.length - 1];
    }
    bar.style.transform = `scaleX(${fraction})`;
    if (next === active) return;
    active?.link.removeAttribute('aria-current');
    active?.inline?.removeAttribute('aria-current');
    next?.link.setAttribute('aria-current', 'location');
    next?.inline?.setAttribute('aria-current', 'location');
    active = next;
  }
  function schedule() {
    if (frame == null) frame = requestAnimationFrame(render);
  }

  // Store only a section number and fraction, scoped to this deployment and
  // chapter. Relative positions survive changes in font size and viewport width.
  const key = 'clrs:reading:v1:' + path;
  let storage, saved;
  try {
    storage = window.localStorage;
    saved = JSON.parse(storage.getItem(key));
  } catch { /* Storage is optional. */ }

  // Opening a bookmark alone must not replace a previous reading position.
  let canSave = !location.hash && !location.search;
  if (!canSave) {
    for (const event of ['wheel', 'pointerdown', 'keydown', 'touchstart']) {
      window.addEventListener(event, () => { canSave = true; }, { once: true, passive: true });
    }
  }
  function save() {
    clearTimeout(timer);
    if (!canSave || !storage || reader.scrollTop < 96) return;
    const index = current();
    if (index < 0) return;
    const { start, height } = bounds(index);
    if (height <= 0) return;
    const fraction = Math.min(1, Math.max(0, (edge() - start) / height));
    try {
      storage.setItem(key, JSON.stringify([index, fraction]));
    } catch {
      storage = null;
    }
  }

  function offerResume([index, fraction]) {
    if (!Number.isInteger(index) || !sections[index] ||
        !Number.isFinite(fraction) || fraction < 0 || fraction > 1) return;
    const { link } = sections[index];
    const resume = document.createElement('a');
    resume.className = 'clrs-resume';
    resume.href = link.href;
    resume.textContent = 'Resume reading';
    resume.setAttribute('aria-label', 'Resume reading in ' + link.textContent.trim());
    resume.title = link.textContent.trim();
    resume.addEventListener('click', event => {
      if (event.button || event.ctrlKey || event.altKey || event.metaKey || event.shiftKey) return;
      event.preventDefault();
      const { start, height } = bounds(index);
      reader.scrollTop += start - edge() + height * fraction;
      reader.tabIndex = -1;
      reader.focus({ preventScroll: true });
    });
    const byline = reader.querySelector('.clrs-chapter-header p');
    if (byline) byline.append(resume);
    else reader.querySelector('h1')?.after(resume);
  }
  if (Array.isArray(saved) && !location.hash && !location.search &&
      performance.getEntriesByType('navigation')[0]?.type !== 'back_forward') {
    offerResume(saved);
  }

  reader.addEventListener('scroll', () => {
    schedule();
    clearTimeout(timer);
    if (storage) timer = setTimeout(save, 350);
  }, { passive: true });
  reader.addEventListener('toggle', schedule, true);
  window.addEventListener('hashchange', schedule);
  window.addEventListener('resize', schedule);
  window.addEventListener('pageshow', schedule);
  window.addEventListener('pagehide', save);
  document.addEventListener('visibilitychange', () => {
    if (document.visibilityState === 'hidden') save();
  });
  schedule();
})();
