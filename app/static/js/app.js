// Progressive enhancement: lean JSON API updates without full-page HTML reloads.
//
// The initial HTML/CSS/JS/Material Web assets are fetched once (and can be
// served from a CDN). After load, each enroll/drop click sends a tiny form POST
// to `/api/enroll` or `/api/drop` and receives a ~90-byte JSON reply instead of
// following a 303 redirect and re-downloading the entire course catalog HTML.
//
// If JavaScript is disabled or the API call fails unexpectedly, the underlying
// HTML `<form method="post" action="/enroll|/drop">` still works normally.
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

  // Fade server-rendered one-shot banners after a non-JS redirect.
  document.querySelectorAll('.banner[role="status"]').forEach(function (el) {
    if (el.classList.contains('js-banner')) return;
    setTimeout(function () { el.style.opacity = '0'; }, 3500);
  });

  function updateCard(form, outcome, sectionId) {
    const card = form.closest('md-outlined-card.section-card');
    if (!card) return;
    const badge = card.querySelector('.badge');
    const foot = card.querySelector('.card-foot');

    if (outcome === 'granted' || outcome === 'already_enrolled') {
      if (badge) {
        badge.className = 'badge badge-ok';
        badge.textContent = 'Enrolled';
      }
      if (foot) {
        foot.innerHTML =
          '<form method="post" action="/drop" class="inline" data-drop>' +
          '<input type="hidden" name="section_id" value="' + String(sectionId) + '">' +
          '<md-outlined-button type="submit">Drop</md-outlined-button></form>';
      }
      bind();
    } else if (outcome === 'dropped' || outcome === 'not_enrolled') {
      if (badge) {
        badge.className = 'badge';
        badge.textContent = 'Open';
      }
      if (foot) {
        foot.innerHTML =
          '<form method="post" action="/enroll" class="inline" data-enroll>' +
          '<input type="hidden" name="section_id" value="' + String(sectionId) + '">' +
          '<md-filled-button type="submit">Enroll</md-filled-button></form>';
      }
      bind();
    } else if (outcome === 'sold_out') {
      if (badge) {
        badge.className = 'badge badge-full';
        badge.textContent = 'Full';
      }
      const btn = form.querySelector('md-filled-button, md-outlined-button');
      if (btn) btn.disabled = true;
    }
  }

  async function submitForm(form) {
    const btn = form.querySelector('md-filled-button, md-outlined-button, md-text-button');
    if (btn && btn.disabled) return;
    if (form._busy) return;
    form._busy = true;
    if (btn) btn.disabled = true;

    const isDrop = form.hasAttribute('data-drop') || form.action.endsWith('/drop');
    const endpoint = isDrop ? '/api/drop' : '/api/enroll';
    const formData = new FormData(form);
    const sectionId = formData.get('section_id');
    const body = new URLSearchParams(formData);

    try {
      const res = await fetch(endpoint, {
        method: 'POST',
        headers: { 'Content-Type': 'application/x-www-form-urlencoded' },
        body: body.toString(),
        credentials: 'same-origin',
      });

      if (res.status === 401) {
        location.href = '/login';
        return;
      }

      const data = await res.json();
      const ok = data.outcome === 'granted' || data.outcome === 'dropped';
      banner(data.reason || data.outcome || 'Done.', ok ? 'ok' : 'warn');
      updateCard(form, data.outcome, sectionId);
    } catch (e) {
      // Degrade cleanly to standard HTML form POST if fetch/JSON fails.
      form.submit();
    } finally {
      form._busy = false;
      if (btn && document.contains(btn)) btn.disabled = false;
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
