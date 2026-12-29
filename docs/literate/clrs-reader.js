/* Progressive enhancements only. Reading and navigation work without JavaScript. */
(() => {
  const index = document.querySelector('#proof-index');
  if (index) {
    const tools = index.querySelector('.proof-tools');
    const field = tools.querySelector('input[type="search"]');
    const chapter = tools.querySelector('select');
    const notes = tools.querySelector('input[type="checkbox"]');
    const groups = [...index.querySelectorAll('section[data-chapter]')].map(group => {
      const title = group.querySelector('h3').textContent;
      const rows = [...group.querySelectorAll('li')].map(row => ({
        row, text: (title + ' ' + row.textContent).toLowerCase()
      }));
      return { group, rows };
    });
    const filter = () => {
      const words = field.value.toLowerCase().trim().split(/\s+/);
      let count = 0;
      for (const { group, rows } of groups) {
        const start = count;
        const selected = !chapter.value || chapter.value === group.dataset.chapter;
        for (const { row, text } of rows) {
          row.hidden = !selected || (notes.checked && !row.id) || !words.every(word => text.includes(word));
          if (!row.hidden) count++;
        }
        group.hidden = count === start;
      }
      tools.querySelector('output').textContent = count ? count + (count === 1 ? ' result' : ' results') : 'No matches';
    };
    tools.querySelector('button').addEventListener('click', () => {
      field.value = chapter.value = '';
      notes.checked = false;
      filter();
      field.focus();
    });
    tools.addEventListener('input', filter);
    tools.hidden = false;
    filter();
  }

  const menu = document.querySelector('.menu-toggle');
  const button = document.querySelector('.hamburger');
  const sidebar = document.querySelector('.sidebar');
  if (menu && button) {
    button.setAttribute('role', 'button');
    button.setAttribute('tabindex', '0');
    button.setAttribute('aria-label', 'Toggle chapter navigation');
    const syncMenu = () => button.setAttribute('aria-expanded', String(menu.checked));
    menu.addEventListener('change', syncMenu);
    button.addEventListener('keydown', event => {
      if (event.key === 'Enter' || event.key === ' ') {
        event.preventDefault();
        menu.checked = !menu.checked;
        syncMenu();
      }
    });
    document.addEventListener('keydown', event => {
      if (event.key === 'Escape' && menu.checked) {
        menu.checked = false;
        syncMenu();
        button.focus();
      }
    });
    sidebar?.addEventListener('click', event => {
      if (event.target.closest('a')) {
        menu.checked = false;
        syncMenu();
      }
    });
    syncMenu();
  }
  document.querySelectorAll('.module-tree summary a').forEach(link => {
    link.addEventListener('click', event => event.stopPropagation());
  });
})();
