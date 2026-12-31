/* Focus a single Lean block without moving the original proof or its anchors. */
(() => {
  if (!window.HTMLDialogElement?.prototype.showModal) return;

  function install() {
    // A text-free control keeps Verso's sibling-based Copy action unchanged.
    // No token scans or per-box handlers are needed while opening a chapter.
    const button = document.createElement('button');
    button.type = 'button';
    button.className = 'clrs-code-expand';
    button.title = 'Open Lean code reader';
    button.setAttribute('aria-label', button.title);
    button.setAttribute('aria-haspopup', 'dialog');
    for (const box of document.querySelectorAll('main .code-box')) {
      box.append(button.cloneNode());
    }
  }

  function source(box, selected, code) {
    // Verso renders separate commands as adjacent block elements. Preserve
    // their line breaks, but leave hidden diagnostics and hover machinery out.
    for (const command of box.querySelectorAll(':scope > code.hl.lean.block')) {
      const copy = command.cloneNode(true);
      for (const note of copy.querySelectorAll('.hover-container, .hover-info')) note.remove();
      for (const wrapper of copy.querySelectorAll('a, .has-info')) {
        if (wrapper.matches('a.const.token')) {
          // Compact references carry their highlighting on the link itself.
          const token = document.createElement('span');
          token.className = 'const token';
          token.append(...wrapper.childNodes);
          wrapper.replaceWith(token);
        } else {
          wrapper.replaceWith(...wrapper.childNodes);
        }
      }
      for (const token of copy.querySelectorAll('[id], [data-binding], [data-verso-hover], .binding-hl')) {
        if (selected && token.id === selected.id) token.classList.add('clrs-code-selected');
        token.removeAttribute('id');
        token.removeAttribute('data-binding');
        token.removeAttribute('data-verso-hover');
        token.classList.remove('binding-hl');
      }
      if (code.lastChild && !code.lastChild.textContent.endsWith('\n')) code.append('\n');
      code.append(...copy.childNodes);
    }
  }

  function openReader(box) {
    const target = box.querySelector('span.const[id]:target');
    const declaration = target || box.querySelector('span.const[id]');
    const dialog = document.createElement('dialog');
    dialog.className = 'clrs-code-reader';
    dialog.setAttribute('aria-label', 'Lean code reader');
    dialog.innerHTML = `
      <div class="clrs-code-heading">
        <strong></strong>
        <button type="button" data-action="close" aria-label="Close code reader" autofocus>Close</button>
      </div>
      <div class="clrs-code-tools">
        <button type="button" data-action="wrap" aria-pressed="true">Wrap lines</button>
        <button type="button" data-action="smaller" aria-label="Decrease font size">A−</button>
        <button type="button" data-action="larger" aria-label="Increase font size">A+</button>
        <button type="button" data-action="copy">Copy code</button>
        <button type="button" data-action="link">Copy link</button>
        <span role="status"></span>
      </div>
      <pre class="clrs-code-view" tabindex="0" aria-label="Lean code"><code class="hl lean"></code></pre>
      <footer class="clrs-code-footer"></footer>`;
    const action = name => dialog.querySelector(`[data-action="${name}"]`);
    const code = dialog.querySelector('code');
    const view = dialog.querySelector('pre');
    const footer = dialog.querySelector('footer');
    const heading = dialog.querySelector('strong');
    const status = dialog.querySelector('[role="status"]');
    heading.textContent = declaration?.dataset.binding?.replace(/^const-/, '') ||
      declaration?.textContent || 'Lean code';
    heading.title = heading.textContent;
    source(box, target, code);

    async function copy(value, label) {
      status.textContent = '';
      try {
        await navigator.clipboard.writeText(value);
        status.textContent = label + ' copied';
      } catch {
        // A plain field also works on file previews and with clipboard access denied.
        const field = document.createElement('textarea');
        field.readOnly = true;
        field.setAttribute('aria-label', label + ' to copy');
        field.value = value;
        status.replaceChildren('Select and copy ', field);
        field.focus();
        field.select();
      }
    }

    let size = 100;
    function resize(step) {
      size += step;
      view.style.fontSize = size / 100 + 'rem';
      action('smaller').disabled = size <= 80;
      action('larger').disabled = size >= 200;
      status.textContent = size + '%';
    }

    action('smaller').onclick = () => resize(-10);
    action('larger').onclick = () => resize(10);
    action('wrap').onclick = event => {
      const unwrapped = view.classList.toggle('clrs-code-unwrapped');
      event.currentTarget.setAttribute('aria-pressed', String(!unwrapped));
    };
    action('copy').onclick = () => copy(code.textContent, 'Code');
    if (declaration) {
      const url = new URL(location.href);
      // Share the declaration without the reader's search terms or other parameters.
      url.search = '';
      url.hash = encodeURIComponent(declaration.id);
      action('link').onclick = () => copy(url.href, 'Link');
    } else {
      action('link').remove();
    }

    action('close').onclick = () => dialog.close();
    dialog.addEventListener('close', () => dialog.remove(), { once: true });
    document.body.append(dialog);
    dialog.showModal();
    document.dispatchEvent(new CustomEvent('clrs:code-open', { detail: { box, dialog, footer } }));
    code.querySelector('.clrs-code-selected')?.scrollIntoView({ block: 'center' });
  }

  document.addEventListener('click', event => {
    const opener = event.target.closest('.clrs-code-expand');
    if (opener) openReader(opener.closest('.code-box'));
  });
  if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', install);
  else install();
})();
