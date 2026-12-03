// Exact fixed-clock determinant, with no division.
// Run: node replay.js
"use strict";
const assert = require("node:assert/strict");
for (const [p, product] of [[653, 596], [1373, 689]]) {
  const m = x => (x % p + p) % p;
  const D = [-1, 20, -120, 300, -330, 132];
  const at = (q, x) => q.reduceRight((v, t) => m(v*x+t), 0);
  const r = Array.from({length:p}, (_, i) => i).filter(x => !at(D, x));
  assert.equal(r.length, 5);
  assert(!r.includes(0));
  let n = 0, q = 1;
  for (const x of r) for (const b of r) if (x !== b) {
    const y = r.filter(v => v !== x && v !== b);
    const P = y.map(v => m(v*(v-b)*(v-x)));
    const Q = y.map(v => m(2*(2*v-b)*(v-x)+v*(v-b)));
    const g = m(m(P[0]*Q[1])*m(Q[2]*(y[2]-y[1]))
              + m(P[1]*Q[2])*m(Q[0]*(y[0]-y[2]))
              + m(P[2]*Q[0])*m(Q[1]*(y[1]-y[0])));
    assert.notEqual(g, 0);
    n++;
    q = m(q*g);
  }
  assert.equal(n, 20);
  assert.equal(q, product);
  console.log(`prime ${p}: ${n} oriented determinants; product ${q}`);
}
