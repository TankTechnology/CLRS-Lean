/* Both Verso interfaces use this bridge. Ordinary reading starts no worker. */
(() => {
  if (typeof document === 'undefined') {
    importScripts('-verso-search/elasticlunr.min.js', '-verso-search/fuzzysort.min.js');
    const engine = import('./clrs-search-engine.js').then(module => {
      self.postMessage({ready: true});
      return module;
    }).catch(() => {
      self.postMessage({unavailable: true});
      return null;
    });
    // Fetch the index in parallel with the worker's module imports. The reader
    // passes only the filenames from the same generated Verso search adapter.
    self.onmessage = async ({data}) => {
      let pending;
      if (data.files) {
        const browse = ['chapter', 'section'].includes(data.page?.category);
        pending = new Map();
        for (const file of data.files) {
          if (!/^clrs-(names|core)\.[\w-]+\.json$/.test(file)) continue;
          if (browse && file.startsWith('clrs-core.')) continue;
          const response = fetch('-verso-search/' + file).catch(() => null);
          pending.set(file, response);
        }
      }
      const module = await engine;
      if (!module) return;
      try {
        if (pending) module.prime?.(pending);
        const result = await module.search(data);
        self.postMessage({id: data.id, result});
      } catch {
        self.postMessage({id: data.id, failed: true});
      }
    };
    return;
  }

  const script = document.currentScript.src;
  const pending = new Map();
  let worker;
  let startup;
  let sequence = 0;
  let blocked = false;

  // Some hosts block workers. The fallback uses the same lazy shards and ranking.
  let fallback;
  let attempt = 0;
  async function local(request) {
    // A failed worker import can still be in the browser's module cache.
    // Give the fallback its own URL and renew it after a failed import.
    if (!fallback) {
      const url = new URL('clrs-search-engine.js', script);
      url.searchParams.set('fallback', String(++attempt));
      fallback = import(url).catch(error => {
        fallback = undefined;
        throw error;
      });
    }
    return (await fallback).search(request);
  }

  function disableWorker() {
    clearTimeout(startup);
    blocked = true;
    worker?.terminate();
    for (const {request, resolve} of pending.values()) resolve(local(request));
    pending.clear();
  }

  function dispatch(request) {
    if (blocked) return local(request);
    if (!worker) {
      try {
        worker = new Worker(script, {name: 'CLRS book search'});
      } catch {
        disableWorker();
        return local(request);
      }
      // An aborted worker script request can leave the browser silent. Limit
      // startup only, so a slow full-text query never starts two rankings.
      startup = setTimeout(disableWorker, 5000);
      worker.onerror = event => {
        event.preventDefault();
        disableWorker();
      };
      worker.onmessage = ({data}) => {
        clearTimeout(startup);
        if (data.ready) return;
        if (data.unavailable) return disableWorker();
        const job = pending.get(data.id);
        if (!job) return;
        pending.delete(data.id);
        if (data.failed) job.reject(new Error('Search data unavailable'));
        else job.resolve(data.result);
      };
    }
    return new Promise((resolve, reject) => {
      request.id = ++sequence;
      if (sequence === 1) request.files = window.clrsSearchFiles;
      pending.set(request.id, {request, resolve, reject});
      worker.postMessage(request);
    });
  }

  window.clrsSearch = (query, limit, page) =>
    dispatch({query, limit, page, docPriorities: window.docPriorities ?? {}});
})();
