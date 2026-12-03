"use strict";
const assert=require("node:assert/strict");
function scan(q, expected) {
  const m=x=>(x%q+q)%q;
  function w(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
  function iv(x){if(!m(x))throw new Error("unit");return w(x,q-2);}
  const at=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
  const roots=Array.from({length:q},(_,x)=>x).filter(x=>at([-1,20,-120,300,-330,132],x)===0);
  assert.ok(m(132)); assert.equal(roots.length,5);
  const D=(p,x)=>m(m(x*x)*m((x-p)*(x-p)));
  const J=(p,x)=>at([0,0,0,m(p*p*iv(3)),m(-p*iv(2)),iv(5)],x);
  const JJ=(p,x)=>at([0,0,0,0,m(p*p*iv(12)),m(-p*iv(10)),iv(30)],x);
  const Jx=(p,x)=>at([0,0,0,0,m(p*p*iv(4)),m(-2*p*iv(5)),iv(6)],x);
  const Jm=(p,r,x)=>m(Jx(p,x)-r*J(p,x));
  const interp=(xs,ys,t)=>m(xs.reduce((s,x,i)=>m(s+m(ys[i]*xs.reduce((p,y,j)=>j===i?p:m(p*m((t-y)*iv(x-y))),1))),0));
  let n=[0,0,0], prod=[1,1,1], bad=[[],[],[]], aux=1;
  function report(i,x,xs){n[i]++;prod[i]=m(prod[i]*x);if(!x)bad[i].push(xs);}
  for(const t of roots)for(const s of roots)if(t!==s){
    const p=m(2*t);assert.ok(!roots.includes(p));
    const x=[t,s], F=x.map(v=>m(J(p,v)*iv(D(p,v))));
    const phi=r=>interp(x,F,r);
    report(0,phi(0),[t,s]);
    for(const r of roots)if(!x.includes(r)){
      aux=m(aux*J(p,r));
      const ds=x.concat(r);
      const q2=ds.map((v,k)=>k<2?m(JJ(p,v)*iv(D(p,v))):m(phi(r)*JJ(p,r)*iv(J(p,r))));
      const qr=ds.map((v,k)=>k<2?m(Jm(p,r,v)*iv(D(p,v))):m(phi(r)*Jm(p,r,r)*iv(J(p,r))));
      const at2=v=>interp(ds,q2,v), atr=v=>interp(ds,qr,v);
      report(1,at2(0),[t,s,r,atr(0)]);
      for(const v of roots)if(!ds.includes(v)){
        const gate=m(m(JJ(p,v)*atr(v))-m(Jm(p,r,v)*at2(v)));
        report(2,gate,[t,s,r,v]);
      }
    }
  }
  assert.deepEqual(n,[20,60,120]);
  assert.deepEqual(prod,expected);
  assert.ok(aux);
  assert.deepEqual(bad,[[],[],[]]);
  console.log(JSON.stringify({q,n,prod,aux,bad}));
}
scan(653,[539,33,396]);
scan(1373,[23,15,958]);
