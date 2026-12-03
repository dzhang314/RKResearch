"use strict";
const assert = require("node:assert/strict");
for (const [q,expected] of [[653,81],[1373,234]]) {
  const m=x=>(x%q+q)%q;
  const f=x=>[-1,20,-120,300,-330,132].reduceRight((r,a)=>m(r*x+a),0);
  assert.ok(m(132));
  const roots=Array.from({length:q},(_,x)=>x).filter(x=>!f(x));
  assert.equal(roots.length,5);
  assert.ok(!roots.includes(0) && !roots.includes(1));
  let product=1,n=0;
  for (const t of roots) for (const s of roots) if (s!==t)
  for (const e of roots) if (e!==t && e!==s) {
    const p=m(2*t);
    assert.ok(!roots.includes(p));
    const a=m(p-t), b=m(p-s), c=m(p-e);
    const value=m(p*m(a*b+a*c+b*c)+2*m(m(a*b)*c));
    assert.ok(value);
    product=m(product*value);
    ++n;
  }
  assert.deepEqual([n,product],[60,expected]);
  console.log(q,roots,n,product);
}
