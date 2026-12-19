// Progressive enhancement only.
//
// The app works entirely without this file: every form is a normal
// method="post" form and every page is server-rendered. What this adds:
//
//   * submit enroll/drop forms with fetch, so the page does not reload and the
//     seat count feels instant;
//   * show a transient status banner from the response;
//   * disable the button while the request is in flight (prevents the classic
//     double-click double-submit).
//
// If anything here fails, the form still submits the old-fashioned way.
(function () {
  'use strict';

  function banner(text, kind) {
    let el = document.querySelector('.js-banner');
    if (!el) {
      el = document.createElement('div');
      el.className = 'js-banner banner';
      el.setAttribute('role', 'status');
      const main = document.querySelector('.page');
      if (main) main.insertBefore(el, main.firstChild);
    }
    el.className = 'js-banner banner banner-' + (kind || 'ok');
    el.textContent = text;
    clearTimeout(el._t);
    el._t = setTimeout(function () { el.remove(); }, 4000);
  }

  // Read the one-shot flash the server rendered (if any) so a reload after a
  // POST shows it once, then fade it.
  document.querySelectorAll('.banner[role="status"]').forEach(function (el) {
    if (el.classList.contains('js-banner')) return;
    setTimeout(function () { el.style.opacity = '0'; }, 3500);
  });

  async function submitForm(form) {
    const btn = form.querySelector('md-filled-button, md-outlined-button, md-text-button');
    if (btn && btn.disabled) return;

    // md-* buttons are not native submits, so the disabled state does not stop
    // a second click by itself. Guard with a flag as well.
    if (form._busy) return;
    form._busy = true;
    if (btn) btn.disabled = true;

    const body = new URLSearchParams(new FormData(form));
    try {
      const res = await fetch(form.action, {
        method: 'POST',
        headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
        body: body.toString(),
        credentials: 'same-origin',
        redirect: 'follow',
      });

      if (!res.ok) throw new Error('HTTP ' + res.status);

      // The server redirects to /student; follow it and swap the main content.
      const html = await res.text();
      const doc = new DOMParser().parseFromString(html, 'text/html');
      const fresh = doc.querySelector('.page');
      const current = document.querySelector('.page');
      if (fresh && current) {
        current.replaceWith(fresh);
        // Re-bind, since the DOM was replaced.
        bind();
        const flash = fresh.querySelector('.banner[role="status"]');
        if (flash) banner(flash.textContent, flash.classList.contains('banner-warn') ? 'warn' : 'ok');
      } else {
        location.reload();
      }
    } catch (e) {
      // On any failure, fall back to a real navigation -- correctness over
      // slickness.
      form.submit();
    } finally {
      form._busy = false;
      if (btn) btn.disabled = false;
    }
  }

  function bind() {
    document.querySelectorAll('form[data-enroll], form[data-drop]').forEach(function (form) {
      if (form._bound) return;
      form._bound = true;
      form.addEventListener('submit', function (ev) {
        ev.preventDefault();
        submitForm(form);
      });
    });
  }

  bind();
})();
