"use strict";
const assert=require("node:assert/strict");
function run(mod) {
 const m=x=>(x%mod+mod)%mod,arr=(n)=>Array(n).fill(0);
 function pw(x,n){let z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;}
 const inv=x=>{if(!m(x))throw Error("unit");return pw(x,mod-2);};
 const dr=f=>{f=f.map(m);while(f.length>1 && !f.at(-1))f.pop();return f;};
 const zero=f=>f.length===1&&!f[0],add=(f,g)=>dr(arr(Math.max(f.length,g.length)).map((_,i)=>(f[i]||0)+(g[i]||0)));
 const sc=(f,k)=>dr(f.map(x=>m(x*k))), sub=(f,g)=>add(f,sc(g,-1));
 const mul=(f,g)=>{const v=arr(f.length+g.length-1);for(let i=0;i<f.length;i++)for(let j=0;j<g.length;j++)v[i+j]=m(v[i+j]+f[i]*g[j]);return dr(v);};
 const mul3=(f,g,h)=>mul(mul(f,g),h), at=(f,x)=>f.reduceRight((z,a)=>m(z*x+a),0);
 const dm=(f,g)=>{if(zero(g))throw Error("div zero");let q=arr(Math.max(1,f.length-g.length+1)),r=f.slice();while(!zero(r)&&r.length>=g.length){let k=r.length-g.length,z=m(r.at(-1)*inv(g.at(-1)));q[k]=z;for(let j=0;j<g.length;j++)r[k+j]=m(r[k+j]-z*g[j]);r=dr(r);}return [dr(q),r];};
 const gcd=(f,g)=>{while(!zero(g)){let [,r]=dm(f,g);f=g;g=r;}return zero(f)?f:sc(f,inv(f.at(-1)));};
 const xpow=(a,n)=>pw(a,n), D=a=>sc(dr([m(a*a),m(-2*a),1]),m(a*a));
 const J=a=>dr([m(xpow(a,5)*inv(5)),m(-xpow(a,4)*inv(2)),m(xpow(a,3)*inv(3))]);
 const U=a=>dr([m(xpow(a,6)*inv(30)),m(-xpow(a,5)*inv(10)),m(xpow(a,4)*inv(12))]);
 const V=(r,a)=>sub(dr([m(xpow(a,6)*inv(6)),m(-2*xpow(a,5)*inv(5)),m(xpow(a,4)*inv(4))]),sc(J(a),r));
 const H=xs=>xs.reduce((z,a)=>mul(z,dr([-a,1])),[1]);
 const int=f=>[0,...f.map((a,i)=>m(a*inv(i+1)))];
 const lamb=(xs,i,a)=>m(xs.reduce((z,s,j)=>j===i?z:m(z*m((a-s)*inv(xs[i]-s))),1));
 const roots=Array.from({length:mod},(_,a)=>a).filter(a=>!at([-1,20,-120,300,-330,132],a));
 assert.ok(m(132));assert.equal(roots.length,5);assert.ok(!roots.includes(0));
 let count=[0,0,0], leaders=[1,1,1], secondLeaders=[1,1,1];
 const outer=(type,x,y,r,v)=>{
   const A=mul(D(x),D(y));
   const Q=a=>add(sc(mul(J(x),D(y)),lamb([x,y],0,a)),sc(mul(J(y),D(x)),lamb([x,y],1,a)));
   const xs=[x,y,r];
   const Psi=(G,a)=>{
     const Y0=sc(mul(G(x),D(y)),lamb(xs,0,a)), Y1=sc(mul(G(y),D(x)),lamb(xs,1,a));
     return r===0?add(Y0,Y1):add(mul(add(Y0,Y1),J(r)),sc(mul(Q(r),G(r)),lamb(xs,2,a)));
   };
   const E=(G,a)=>sub(mul(U(a),Psi(G,a)),mul(G(a),Psi(U,a)));
   let first,second,k,degree;
   if(type===0){
     first=Q(0);second=E(a=>V(0,a),v);k=1;degree=2;
   } else if(type===1){
     first=Q(0);second=Psi(U,0);k=1;degree=2;
   } else {
     const h=H([0,x,y]), jb0=int([0,0,...h]), jb1=int([0,...h]), jb2=int(h);
     const JB=a=>dr([at(jb0,a),m(-3*at(jb1,a)*inv(2)),m(at(jb2,a)*inv(2))]);
     const B=a=>sc(dr([m(a*a),m(-3*a*inv(2)),inv(2)]),at(h,a));
     const delta=sub(mul(D(r),Q(r)),mul(J(r),A));
     const G=a=>sub(mul(delta,JB(a)),mul3(B(r),Q(r),J(a)));
     first=E(a=>V(r,a),v);second=E(G,v);k=4;degree=3;
   }
   assert.deepEqual(first.slice(0,k),arr(k)); // proved over the original field in README
   const normalized=dr(first.slice(k));
   assert.equal(normalized.length-1,degree);
   assert.deepEqual(gcd(normalized,second),[1]);
   ++count[type];leaders[type]=m(leaders[type]*normalized.at(-1));
   secondLeaders[type]=m(secondLeaders[type]*second.at(-1));
 };
 for(let i=0;i<roots.length;i++)for(let j=i+1;j<roots.length;j++){
   const x=roots[i],y=roots[j];
   for(const v of roots)if(v!==x&&v!==y)outer(0,x,y,0,v);
   for(const r of roots)if(r!==x&&r!==y){
     outer(1,x,y,r,0);
     for(const v of roots)if(v!==x&&v!==y&&v!==r)outer(2,x,y,r,v);
   }
 }
 assert.deepEqual(count,[30,30,60]);
 if(mod===653){
   assert.deepEqual(leaders,[587,587,600]);assert.deepEqual(secondLeaders,[529,520,100]);
 } else {
   assert.deepEqual(leaders,[253,253,44]);assert.deepEqual(secondLeaders,[783,1332,949]);
 }
 console.log(JSON.stringify({mod,roots,count,leaders,secondLeaders}));
}
for(const mod of [653,1373]) run(mod);
