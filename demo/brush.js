'use strict';

// a click or keypress is handled by the button. once a stroke crosses a
// boundary, paint one value throughout and consume the trailing pointer click.
function attachBrush(grid, columns, apply) {
  const index = node => Array.prototype.indexOf.call(grid.children, node);
  let stroke;
  grid.addEventListener('pointerdown', e => {
    const start = index(e.target);
    if (!e.isPrimary || e.button !== 0 || start < 0) return;
    stroke = {
      id: e.pointerId, prev: start, width: columns(), moved: false,
      draw: e.target.getAttribute('aria-pressed') !== 'true'
    };
    e.target.setPointerCapture(e.pointerId);
  });
  grid.addEventListener('pointermove', e => {
    if (!stroke || stroke.id !== e.pointerId || !(e.buttons & 1)) return;
    const next = index(document.elementFromPoint(e.clientX, e.clientY));
    if (next < 0 || next === stroke.prev || stroke.width !== columns()) return;
    const w = stroke.width;
    const x = stroke.prev % w, y = Math.floor(stroke.prev / w);
    const dx = next % w - x, dy = Math.floor(next / w) - y;
    const steps = Math.max(Math.abs(dx), Math.abs(dy));
    // fill the gaps left by quick movements, also on the 64-bit editor.
    let mask = 0n;
    for (let t = 0; t <= steps; t++) {
      const cell = Math.round(y + dy*t/steps)*w + Math.round(x + dx*t/steps);
      mask |= 1n << BigInt(grid.childElementCount - 1 - cell);
    }
    stroke.prev = next;
    stroke.moved = true;
    apply(mask, stroke.draw);
  });
  grid.addEventListener('click', e => {
    if (stroke?.moved && e.detail) {
      e.preventDefault();
      e.stopPropagation();
    }
    stroke = null;
  }, true);
  grid.addEventListener('pointercancel', () => { stroke = null });
}
