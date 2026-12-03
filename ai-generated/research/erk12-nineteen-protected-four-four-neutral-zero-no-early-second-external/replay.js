"use strict";
const assert = require("node:assert/strict");
const run=q=>{
function m(x){return (x%q+q)%q;} function pw(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
function inv(x){if(!m(x))throw new Error('unit');return pw(x,q-2);}
function mul(f,g){const z=Array(f.length+g.length-1).fill(0);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)z[i+j]=m(z[i+j]+f[i]*g[j]);return z;}
const at=(f,x)=>f.reduceRight((z,y)=>m(z*x+y),0),H=ys=>ys.reduce((f,y)=>mul(f,[-y,1]),[1]),J=f=>[0,...f.map((y,i)=>m(y*inv(i+1)))];
const roots=Array.from({length:q},(_,x)=>x).filter(x=>!at([-1,20,-120,300,-330,132],x));
assert.ok(m(132));
assert.equal(roots.length,5); assert.ok(!roots.includes(0) && !roots.includes(1));
let g0=1,g1=1,gc=1,n0=0,n1=0,nc=0,bad=[];
for(const a of roots)for(const v of roots){
 const z=at(J(mul([0,1],H(roots.filter(x=>x!==v)))),a);
 gc=m(gc*z);nc++;if(!z)bad.push([a,v,"missing mate"]);
}
for(const t of roots)for(const s of roots)if(s!==t)for(const e of roots)if(e!==s&&e!==t){
  const p=m(2*t),L=H([t,s,e]), Lp=at(L,p),C=m(p*p*p*inv(30));
  if(!Lp||roots.includes(p))throw Error('genuine p guard');
  const Rc=x=>m(Lp*m(x*x*inv(5)-3*p*x*inv(10)+p*p*inv(30)) + C*m(Lp-at(L,x))*inv(x-p));
  const h=Rc(0);g0=m(g0*h);n0++;if(!h)bad.push([t,s,e,'origin-first']);
  for(const r of roots)if(r!==t&&r!==s&&r!==e){
    const u=Rc(r);
    for(const a of roots){
      const I=at(J(mul([0,0,0,1],H([p,p]))),a), M=at(J(mul([0,1],mul(H([p]),L))),a);
      const Z=m(m(u*I)+m(C*m(r*r)*M));
      g1=m(g1*Z);n1++; if(!Z)bad.push([t,s,e,r,a,"four positive"]);
    }
  }
}
return {q,roots,gc,g0,g1,nc,n0,n1,bad:bad.slice(0,8),countbad:bad.length};
};
for (const [q,gc,g0,g1] of [[653,492,458,552],[1373,21,437,497]]) {
  const r = run(q);
  assert.deepEqual([r.nc,r.n0,r.n1,r.countbad],[25,60,600,0]);
  assert.deepEqual([r.gc,r.g0,r.g1],[gc,g0,g1]);
  console.log(JSON.stringify(r));
}
