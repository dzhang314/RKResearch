// Original last-four one-dirty reflected clock gates.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p, pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);};
 const div=(x,y)=>m(m(x)*inv(y));const D=[-1,20,-120,300,-330,132],at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0);
 const r=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i));if(r.length!==5||r.includes(0)||r.includes(1))return null;
 let n=0,n1=0,n2=0,iProd=1,iiProd=1,gProd=1,bad=[];
 for(const a of r)for(const b of r)if(a!==b)for(const x of r)if(x!==a&&x!==b)for(const [y,z] of [[1,x],[x,1]]){
   n++;const g=m(3*m((b-a)*z)-m(b*(4*b-5*a)));
   if(g){n1++;iProd=m(iProd*g);}else bad.push([a,b,x,y,z,"I"]);
   const uN=m(m(a*(2*b-a))*m((b-y)*(b-z))),uD=m(m((a-y)*(a-z))*m(b*b)*m(b-2*a));
   const gs=[uN,uD,b-a,3*a-2*b];
   if(gs.some(g=>!m(g))){bad.push([a,b,x,y,z,"guard",gs]);continue;}
   for(const q of gs)gProd=m(gProd*q);
   const u=div(uN,uD);
   const RB=m(div(a,2)+m(m(u*b)*m(div(a,2)-div(b,3))));
   const rr=m(div(a,3)+m(m(RB-div(a,3))*div(y-a,b-a)));
   const dr=div(m(-a*m(m(u*b)+1))*m(y-a),2*(b-a));
   const rhs=m(-div(a,2)+m(m(a+inv(u))*div(rr-div(a,2),b-a)));
   const h=m(dr-rhs);
   if(h){n2++;iiProd=m(iiProd*h);}else bad.push([a,b,x,y,z,"II",u,RB,rr,dr,rhs]);
 }
 return {p,r,n,n1,n2,iProd,iiProd,gProd,bad};
};
for (const [p,iProd,iiProd,gProd] of [[1373,1047,1030,864],[653,172,562,519]]) {
 const r=run(p);
 assert(r);
 assert.deepEqual([r.n,r.n1,r.n2,r.iProd,r.iiProd,r.gProd,r.bad],[120,120,120,iProd,iiProd,gProd,[]]);
 console.log(JSON.stringify(r));
}
