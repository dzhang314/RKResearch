"use strict";const assert=require("node:assert/strict");
for(const [p,expected,guard] of [[653,434,2],[1373,363,1262]]){
 const m=x=>(x%p+p)%p;function pow(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
 const inv=x=>{assert.ok(m(x));return pow(x,p-2);},div=(x,y)=>m(m(x)*inv(y)), ev=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
 const X=Array.from({length:p},(_,i)=>i).filter(i=>!ev([-1,20,-120,300,-330,132],i));
 assert.ok(m(132));assert.equal(X.length,5);assert.ok(!X.includes(0)&&!X.includes(1));
 let n=0,prod=1,g=1,bad=[];
 for(const a of X)for(const b of X)if(b!==a){
   const Ua=m(-a*a*inv(2)),Ub=m(b*b*m(div(b,a)-3*inv(2))),va=div(Ua,a),vb=div(Ub,b);
   g=m(g*Ub);
   const qB=m(b*b*inv(2)+Ub);
   const Ra=div(a*a,2),Rb=div(m(a*a*qB)-div(pow(b,4),4),Ub),Da=0,Db=div(va*qB,Ub);
   for(const c of X)if(c!==a&&c!==b){
     const RC=m(Ra+m(div(c-a,b-a)*m(Rb-Ra))),DC=m(div(c-a,b-a)*Db);
     const H=u=>{
       const t0=m(c*c*inv(2)+u),t1=m(pow(c,3)*inv(3)+m(div(2*a,3)*u));
       const qb=div(t1-a*t0,b-a),qa=m(t0-qb);
       return [m(a*a*qa+b*b*qb-div(pow(c,4),4)-u*RC),m(va*qa+vb*qb-u*DC)];
     };
     const [f,g]=H(0),[f1,g1]=H(1), de=m(f*g1-g*f1);
     if(!de)bad.push([a,b,c]); ++n;prod=m(prod*de);
   }
 }
 assert.equal(n,60);assert.equal(prod,expected);assert.equal(g,guard);assert.deepEqual(bad,[]);
 console.log({p,n,prod,g});
}
