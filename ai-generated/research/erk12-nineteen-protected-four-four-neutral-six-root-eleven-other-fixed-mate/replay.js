"use strict";const assert=require("node:assert/strict");
function run(p,expected){
 const m=x=>(x%p+p)%p;
 function pow(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
 const inv=x=>{assert.ok(m(x));return pow(x,p-2);}, evalp=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
 const roots=Array.from({length:p},(_,i)=>i).filter(i=>!evalp([-1,20,-120,300,-330,132],i));
 assert.ok(m(132));assert.equal(roots.length,5);assert.ok(!roots.includes(0)&&!roots.includes(1));
 const B=(x,a,y)=>m(y*y*m((y-a)*(y-a))*m(y-x));
 const rho=(x,a,y)=>m(2*y*m((y-a)*(y-a))*m(y-x)+2*y*y*m(y-a)*m(y-x)+y*y*m((y-a)*(y-a)));
 function d3(M){
  return m(m(M[0][0]*m(M[1][1]*M[2][2]-M[1][2]*M[2][1]))-m(M[0][1]*m(M[1][0]*M[2][2]-M[1][2]*M[2][0]))+m(M[0][2]*m(M[1][0]*M[2][1]-M[1][1]*M[2][0])));
 }
 let n=0,prod=1,bad=[];
 for(const x of roots)for(const a of roots)if(a!==x){
   const det=d3(roots.filter(y=>y!==x&&y!==a).map(y=>{const q=rho(x,a,y);return [q,m(y*q),B(x,a,y)];}));
   if(!det)bad.push([x,a]); ++n;prod=m(prod*det);
 }
 assert.equal(n,20);assert.equal(prod,expected);assert.deepEqual(bad,[]);
 console.log({p,n,prod,bad});
}
run(653,261);
run(1373,1004);
