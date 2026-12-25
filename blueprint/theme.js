// Run in the document head so a saved preference applies before the first paint.
(() => {
  const key = 'novikov-blueprint-theme';
  const system = matchMedia('(prefers-color-scheme: dark)');
  const picker = document.createElement('select');
  picker.id = 'novikov-theme';
  picker.setAttribute('aria-label', 'Color theme');
  picker.add(new Option('System', 'system'));
  picker.add(new Option('Light', 'light'));
  picker.add(new Option('Dark', 'dark'));

  function apply() {
    const dark = picker.value === 'system' ? system.matches : picker.value === 'dark';
    document.documentElement.classList.toggle('novikov-dark', dark);
  }

  function restore() {
    try {
      const saved = localStorage.getItem(key);
      picker.value = saved === 'light' || saved === 'dark' ? saved : 'system';
    } catch {
      // Storage may be disabled. The picker still works within this page.
    }
    apply();
  }

  restore();
  system.addEventListener('change', apply);
  picker.addEventListener('change', () => {
    apply();
    try {
      if (picker.value === 'system') localStorage.removeItem(key);
      else localStorage.setItem(key, picker.value);
    } catch { /* Keep the in-page selection. */ }
  });
  window.addEventListener('storage', event => {
    if (event.key === key || event.key === null) restore();
  });
  window.addEventListener('pageshow', event => {
    if (event.persisted) restore();
  });
  document.addEventListener('DOMContentLoaded', () => {
    const label = document.createElement('label');
    label.className = 'novikov-theme';
    label.title = 'Color theme';
    label.append(picker);
    document.querySelector('header .header-title-wrapper')?.after(label);
  });
})();
