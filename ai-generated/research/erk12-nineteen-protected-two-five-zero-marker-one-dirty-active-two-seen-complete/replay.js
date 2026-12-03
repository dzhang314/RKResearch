// Active exact two seen: all original first-score, raw-origin and dirty-repeat tests.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;},
 inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);}, div=(x,y)=>m(m(x)*inv(y));
 const mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;};
 const at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0),J=q=>[0,...q.map((v,k)=>div(v,k+1))],
 H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]), prod=ys=>ys.reduce((r,y)=>m(r*y),1);
 const D=[-1,20,-120,300,-330,132],roots=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i));
 if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 let n=0,g0=1,g1=1,g2=1,g3=1,g4=[1,1],nd=[0,0],ng=0,no=0,bad=[];
 for(const a of roots)for(const b of roots)if(a!==b)for(const x of roots){
   const t=div(a,2),z=div(b,t),y=div(x,t),f=mul([0,1],H([2,z]));
   const w=[0,1,2].map(j=>at(J([...Array(j).fill(0),...f]),y));
   const n0=m(w[1]-w[0]), n1=m(w[2]-w[1]);
   n++;
   if(!n0){bad.push([a,b,x,"m1-m0"]);continue;}g0=m(g0*n0);
   const r=div(n1,n0),gv=[z,z-1,z-2,r,r-1,r-2,r-z];if(gv.some(v=>!m(v))){bad.push([a,b,x,"clocks",z,r]);continue;}
   const U=div(n0,r-1),T=m(w[0]-U),V=m(-r*div(T,U)),V6=m(m(z*z)*(2-z));
   if(!V){bad.push([a,b,x,"v"]);continue;}
   g1=m(g1*m(V*prod(gv)));
   const K=m((1-r)*T),sites=[1,2,z,r],vals=[1,m(-4),V6,V];
   const P=sites.map(a0=>{const h=mul([0,1],H(sites.filter(b0=>b0!==a0)));return div(at(J(h),y),at(h,a0));});
   const B=sites.map((a0,i)=>div(K,m(vals[i]*prod(sites.filter(b0=>b0!==a0).map(b0=>a0-b0)))));
   // Physical u is initialized using pooled predecessors at t,p,s and the d-tap V/2.
   const M1=div(m(r*r)-V,2),M2=div(m(m(r*r)*r)-V,3),M3=div(pw(r,4)+m(V*(r-2)),4);
   const M4=m(m(z+3)*M3-m(3*z+2)*M2+m(2*z)*M1);
   const Wr=m(pw(r,5)-5*M4+m(V*m(r*r+r-3)));
   const Ws=div(m(z*z)*m((z-1)*(3*z-7)),3),Wq=div(-m(z*z*z)*m(3*z*z-15*z+20),12),Wp=div(-4,3);

   const E=m(m(B[2]*Ws)+m(B[3]*Wr)+m((P[1]-B[1])*Wp)+m((P[2]-B[2])*Wq));
   if(E){ng++;g2=m(g2*E);}else bad.push([a,b,x,"Aw",r,V]);
   // Original origin after the first u, but before the later dirty peer.
   const PP=sites.map(a0=>{const h=mul([0,1],H(sites.filter(b0=>b0!==a0)));return div(-inv(5),at(h,a0));});
   const bs=div(m(1+PP[0]-m((r-2)*m(V*PP[3]))),m((z-2)*V6));
   const bp=div(m(PP[0]+m(V6*bs)+m(V*PP[3])),4);
   const origin=m(m(bs*Ws)+m(PP[3]*Wr)+m((PP[1]-bp)*Wp)+m((PP[2]-bs)*Wq));
   const Q=sites.slice(0,3).map(a0=>{const h=mul([0,1],H(sites.slice(0,3).filter(b0=>b0!==a0)));return div(at(J(h),z),at(h,a0));});
   const qp=div(m(Q[0]+m(V6*Q[2])),4);
   if(!Wq){bad.push([a,b,x,"Wq"]);continue;}
   const qR=div(m(m(Q[2]*Ws)+m((Q[1]-qp)*Wp)),Wq);
   const Eo=m(origin+div(2*qR,z-2));
   if(Eo){no++;g3=m(g3*Eo);}else bad.push([a,b,x,"origin",r,V]);
   for(const [j,e] of [[0,1],[1,r]]){
      const Z=m(origin-div(m(e-2)*qR,z-2));
      if(Z){nd[j]++;g4[j]=m(g4[j]*Z);}else bad.push([a,b,x,"dirty-Aw",e,r,V,qR,origin]);
   }
 }
 return {p,roots,n,ng,no,g0,g1,g2,g3,g4,nd,nbad:bad.length,bad:bad.slice(0,8)};
};
for(const [p,g0,g1,g2,g3,g4] of [[2029,66,511,1673,1573,[911,1057]],[2753,1920,1990,1151,2266,[573,1089]],[2767,2007,2701,2358,2057,[2503,2663]]]) {
 const r=run(p); assert(r); assert.deepEqual([r.n,r.ng,r.no,r.g0,r.g1,r.g2,r.g3,r.g4,r.nd,r.nbad],[100,100,100,g0,g1,g2,g3,g4,[100,100],0]); console.log(JSON.stringify(r));
}
