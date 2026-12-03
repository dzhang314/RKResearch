
"use strict";
const assert=require("node:assert/strict");
for(const [p,expectedLead,expectedNorms] of [[653,406,238],[1373,1197,326]]){
 const m=x=>(x%p+p)%p;function pw(x,n){let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;}
 const iv=x=>{assert.ok(m(x));return pw(x,p-2);};
 const clean=f=>{f=f.map(m);while(f.length>1&&!f.at(-1))f.pop();return f;};
 const zero=f=>f.length===1&&!f[0],sc=(a,c)=>clean(a.map(x=>m(x*c)));
 const add=(a,b)=>clean(Array.from({length:Math.max(a.length,b.length)},(_,i)=>m((a[i]||0)+(b[i]||0))));
 const sub=(a,b)=>add(a,sc(b,-1));
 const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=m(r[i+j]+a[i]*b[j]);return clean(r);};
 const hull=xs=>xs.reduce((a,x)=>mul(a,[-x,1]),[1]), J=f=>[0,...f.map((a,i)=>m(a*iv(i+1)))];
 const at=(f,x)=>f.reduceRight((r,a)=>m(r*x+a),0);
 function quo(a,b){assert.ok(!zero(b));let r=a.slice(),q=Array(Math.max(1,a.length-b.length+1)).fill(0);while(!zero(r)&&r.length>=b.length){const k=r.length-b.length,v=m(r.at(-1)*iv(b.at(-1)));q[k]=v;for(let j=0;j<b.length;j++)r[j+k]=m(r[j+k]-v*b[j]);r=clean(r);}return [clean(q),r];}
 function gcd(a,b){while(!zero(b)){const [,r]=quo(a,b);[a,b]=[b,r];}return zero(a)?a:sc(a,iv(a.at(-1)));}
 const pd=M=>M.length===1?M[0][0]:M[0].reduce((r,c,j)=>add(r,sc(mul(c,pd(M.slice(1).map(a=>a.filter((_,k)=>k!==j)))),j%2?-1:1)),[0]);
 const fixed=Array.from({length:p},(_,i)=>i).filter(i=>!at([-1,20,-120,300,-330,132],i));
 assert.ok(m(132));assert.equal(fixed.length,5);assert.ok(!fixed.includes(0)&&!fixed.includes(1));
 let n=0,lead=1,norms=1,bad=[];
 for(const x of fixed){
  const ys=fixed.filter(y=>y!==x), card=ys.map(y=>hull(ys.filter(t=>t!==y))), h=ys.map((y,i)=>at(card[i],y));
  const prim=ys.map((y,i)=>sc(J([0,...card[i]]),iv(m(y*h[i]))));
  const T=ys.map(y=>prim.map(f=>at(f,y)));
  for(let e=0;e<4;e++){
   const N=T.map((r,i)=>r.map((v,j)=>i===j?clean([v,m(ys[e]-ys[i])]):[v]));
   const F=pd(N); if(F.length!==4){bad.push([x,ys[e],"degree",F]);continue;}
   const unit=f=>gcd(F,f).length===1;
   const M=(a,b)=>quo(mul(a,b),F)[1];
   const R=a=>{
     if(!unit(a))throw Error("nonunit");
     let u=F,v=a,s=[0],t=[1];
     while(!zero(v)){const [q,r]=quo(u,v);[u,v]=[v,r];[s,t]=[t,sub(s,M(q,t))];}
     return sc(s,iv(u[0]));
   };
   let r=null;
   for(let q=0;q<4;q++){
     const rr=ys.map((_,j)=>sc(pd(N.filter((_,i)=>i!==j).map(row=>row.filter((_,i)=>i!==q))),j%2?-1:1));
     if(rr.every(unit)){r=rr;break;}
   }
   if(!r){bad.push([x,ys[e],"cofactor"]);continue;}
   const W=r.map((z,i)=>sc(R(z),iv(h[i])));
   const vals=[0,1].map(k=>ys.map((y,i)=>M(sc(r[i],h[i]),ys.reduce((v,z,j)=>add(v,sc(W[j],m(T[i][j]*pw(z,k)))),[0]))));
   const small=ys.slice(0,3);
   const polys=vals.map(w=>{
     const rr=[[0],[0],[0]];
     for(let i=0;i<3;i++){
       const h=hull(small.filter((_,k)=>k!==i)), den=iv(at(h,small[i]));
       for(let j=0;j<3;j++)rr[j]=add(rr[j],sc(w[i],m(h[j]*den)));
     }
     assert.ok(zero(sub(rr.reduce((f,z,i)=>add(f,sc(z,pw(ys[3],i))),[0]),w[3])));
     return rr;
   });
   const [f,g]=polys;
   const dr= Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>(i<2?f[2-j+i]:g[2-j+i-2])||[0]));
   const det=(B)=>B.length===1?B[0][0]:B[0].reduce((r,v,j)=>add(r,sc(M(v,det(B.slice(1).map(row=>row.filter((_,i)=>i!==j)))),j%2?-1:1)),[0]);
   const ans=det(dr);if(!unit(ans))bad.push([x,ys[e],"raw res",gcd(F,ans)]);
   lead=m(lead*F.at(-1));
   const nm=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>[M(ans,Array(j).fill(0).concat([1]))[i]||0]));
   norms=m(norms*pd(nm)[0]);
   ++n;
  }
 }
 assert.equal(n,20);assert.equal(lead,expectedLead);assert.equal(norms,expectedNorms);assert.deepEqual(bad,[]);
 console.log(JSON.stringify({p,n,lead,norms}));
}
