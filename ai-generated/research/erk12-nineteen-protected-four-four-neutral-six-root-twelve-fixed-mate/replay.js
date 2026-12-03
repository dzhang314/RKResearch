"use strict";
const assert=require("node:assert/strict");
function run(p, expected) {
 const m=x=>(x%p+p)%p;
 function pw(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
 const iv=x=>{assert.ok(m(x));return pw(x,p-2);};
 const evalp=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
 const J=f=>[0,...f.map((a,i)=>m(a*iv(i+1)))];
 const F=[0,-1,20,-120,300,-330,132],G=J(F);
 const nodes=Array.from({length:p},(_,i)=>i).filter(x=>!evalp(F.slice(1),x));
 assert.ok(m(132)); assert.equal(nodes.length,5);
 assert.ok(!nodes.includes(0)&&!nodes.includes(1));
 let count=0,product=1,bad=[];
 for(const a of nodes) {
   const f=Array(6); f[5]=F[6];
   for(let i=5;i>=1;i--) f[i-1]=m(F[i]+a*f[i]);
   assert.equal(m(F[0]+a*f[0]),0);
   const H=J(f);
   for(const x of nodes)if(x!==a)for(const y of nodes)if(y!==x){
      const det=m(m(evalp(H,x)*evalp(G,y))-m(evalp(H,y)*evalp(G,x)));
      ++count; product=m(product*det); if(!det)bad.push([a,x,y]);
   }
 }
 assert.equal(count,80);assert.equal(product,expected);assert.deepEqual(bad,[]);
 console.log(JSON.stringify({p,nodes,count,product,bad}));
}
run(653,628);
run(1373,911);
