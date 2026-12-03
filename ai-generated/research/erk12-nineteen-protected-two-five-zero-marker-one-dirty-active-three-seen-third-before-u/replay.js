// Actual first three clean raw mates before the fourth v block.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;},
 inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);},div=(x,y)=>m(m(x)*inv(y));
 const mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;};
 const at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0),J=q=>[0,...q.map((v,k)=>div(v,k+1))],H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]);
 const D=[-1,20,-120,300,-330,132],roots=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i));
 if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 let n=0,g=1,guards=1,bad=[];
 for(const a of roots)for(const b of roots)if(a!==b)for(const c of roots)if(c!==a&&c!==b){
   const t=div(a,2),z=div(b,t),y=div(c,t);
   if(z===1||z===2){bad.push([a,b,c,"z"]);continue;}
   const sites=[1,2,z],pool=r=>sites.map(s=>{const h=mul([0,1],H(sites.filter(v=>v!==s)));return div(at(J(h),r),at(h,s));});
   const V6=m(z*z*m(2-z)),Ws=div(m(z*z)*m((z-1)*(3*z-7)),3),Wp=div(-4,3),Wq=div(-m(z*z*z)*m(3*z*z-15*z+20),12);
   if(!Wq){bad.push([a,b,c,"Wq"]);continue;}
   guards=m(guards*m(V6*Wq));
   const Q=pool(z),qp=div(m(Q[0]+m(V6*Q[2])),4);
   const Lq=div(m(m(Q[2]*Ws)+m((Q[1]-qp)*Wp)),Wq);
   const B=pool(y),M4=m(B[0]+m(16*B[1])+m(pw(z,4)*B[2])),W=m(pw(y,5)-5*M4);
   const bs=div(W+B[0],m((z-2)*V6)),bp=div(B[0]+m(V6*bs),4);
   const Aw=m(m(bs*Ws)+m((B[1]-bp)*Wp)+m((B[2]-bs)*Wq));
   const E=m(Aw-m(W*div(m((y-2)*Lq),z-2)));
   n++;if(E)g=m(g*E);else bad.push([a,b,c]);
 }
 return {p,roots,n,g,guards,nbad:bad.length,bad:bad.slice(0,8)};
};
for(const [p,g,guards] of [[1373,855,519],[2029,778,1681]]) {
 const r=run(p); assert(r); assert.deepEqual([r.n,r.g,r.guards,r.nbad],[60,g,guards,0]); console.log(JSON.stringify(r));
}
