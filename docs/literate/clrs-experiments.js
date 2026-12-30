/* All cases and proofs are readable offline. Only navigation changes here. */
(() => {
  const tools = document.querySelector('.tools');
  if (tools) {
    const query = tools.querySelector('input');
    const mode = tools.querySelector('select');
    const filter = () => {
      const term = query.value.trim().toLowerCase();
      let count = 0;
      for (const group of document.querySelectorAll('.group')) {
        let any = false;
        for (const row of group.querySelectorAll('li')) {
          const visible = (mode.value === 'all' || mode.value === row.dataset.mode ||
            (mode.value === 'cost' && row.dataset.mode === 'replay')) &&
            (row.textContent.toLowerCase().includes(term) || row.dataset.id.includes(term));
          row.hidden = !visible;
          if (visible) { count++; any = true; }
        }
        group.hidden = !any;
      }
      tools.querySelector('output').textContent = count === 1 ? '1 match' : count + ' matches';
    };
    tools.hidden = false;
    query.addEventListener('input', filter);
    mode.addEventListener('change', filter);
    window.addEventListener('pageshow', filter);
    filter();
    return;
  }

  const picker = document.querySelector('#example');
  if (!picker) return;
  const samples = Array.from(document.querySelectorAll('.sample'));
  const params = new URLSearchParams(location.search);
  const clamp = (v, max) => Math.min(max, Math.max(1, parseInt(v, 10) || 1));
  function select(index, step, save) {
    const sample = samples[index - 1];
    picker.value = String(index);
    for (const node of samples) node.hidden = node !== sample;
    const frames = sample.querySelectorAll('.frame');
    const current = clamp(step, frames.length);
    frames.forEach((node, i) => { node.hidden = i + 1 !== current; });
    const controls = sample.querySelector('.controls');
    controls.hidden = frames.length < 2;
    controls.querySelector('input').value = current;
    controls.querySelector('output').value = current + ' / ' + frames.length;
    controls.querySelector('[data-move="-1"]').disabled = current === 1;
    controls.querySelector('[data-move="1"]').disabled = current === frames.length;
    if (save) {
      const url = new URL(location.href);
      url.searchParams.set('case', index);
      url.searchParams.set('step', current);
      history.replaceState(null, '', url);
    }
  }
  picker.parentElement.hidden = false;
  picker.addEventListener('change', () => select(Number(picker.value), 1, true));
  samples.forEach((sample, i) => {
    sample.querySelector('.sample-name').hidden = true;
    const slider = sample.querySelector('input');
    slider.addEventListener('input', () => select(i + 1, slider.value, true));
    for (const button of sample.querySelectorAll('button')) {
      button.addEventListener('click', () => select(i + 1,
        Number(slider.value) + Number(button.dataset.move), true));
    }
  });
  select(clamp(params.get('case'), samples.length), params.get('step'), false);
})();
