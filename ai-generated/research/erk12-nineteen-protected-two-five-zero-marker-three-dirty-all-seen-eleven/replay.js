// No prior dirty peer: sextic fixed-score rank and actual next-row tests.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p, pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;},
 inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);},
 add=(...ps)=>Array.from({length:Math.max(...ps.map(q=>q.length))},(_,i)=>m(ps.reduce((s,q)=>s+(q[i]??0),0))),
 sc=(q,d)=>q.map(v=>m(v*d)),mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;},
 at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0),
 J=q=>[0,...q.map((v,k)=>m(v*inv(k+1)))],
 H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]),
 id=n=>Array.from({length:n},(_,i)=>i),
 ps=ar=>ar.length===0?[[]]:ar.flatMap(v=>ps(ar.filter(w=>w!==v)).map(r=>[v,...r])),
 triples=ps([0,1,2,3]).map(s=>s.slice(0,3)).filter(s=>s[0]<s[1]&&s[1]<s[2]),
 polyDet=(M,times=mul)=>ps(id(M.length)).reduce((s,q)=>{
   let r=[1],sign=1;for(const i of id(M.length)){r=times(r,M[i][q[i]]);for(let j=i+1;j<M.length;j++)if(q[i]>q[j])sign=-sign;}return add(s,sc(r,sign));
 },[0]),
 det=M=>{M=M.map(r=>r.slice());let v=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];v=m(-v);}const h=M[i][i];v=m(v*h);for(let j=i+1;j<M.length;j++){const q=m(M[j][i]*inv(h));for(let t=i;t<M.length;t++)M[j][t]=m(M[j][t]-q*M[i][t]);}}return v;};
 function quotient(poly,n){
   const lead=inv(poly[n]), a=id(n).map(i=>m(-lead*poly[i]));
   const red=u=>{const r=u.slice();for(let i=r.length-1;i>=n;i--)for(let j=0;j<n;j++)r[i-n+j]=m(r[i-n+j]+r[i]*a[j]);return id(n).map(i=>r[i]??0);};
   const times=(v,w)=>red(mul(v,w));
   const norm=u=>det(id(n).map(j=>{const ej=Array(j+1).fill(0);ej[j]=1;return times(ej,u);}));
   return {red,times,norm};
 }
 const D=[-1,20,-120,300,-330,132],roots=id(p).filter(i=>!at(D,i));
 if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 let n=0, scores=0, dirty=0, lp=1, gl=1, xc=1, ns=1, nd=1, bad=[];
 for(const X of roots){
   const Y=roots.filter(y=>y!==X);
   const lag=Y.map(y=>{const v=mul([0,1],H(Y.filter(z=>z!==y)));return J(sc(v,inv(at(v,y))));});
   const T=Y.map(y=>Y.map((_,j)=>at(lag[j],y))),L=lag.map(q=>at(q,X));
   for(const v of L){if(!v)throw Error("lambda zero");lp=m(lp*v);}
   const K=T.map((t,i)=>t.map((v,j)=>[v,i===j?m(-Y[i]):0]));
   const rows=[L.map(v=>[v])];
   for(let j=1;j<=3;j++)rows.push(Y.map((_,i)=>add(...Y.map((__,k)=>mul(rows[j-1][k],K[k][i])))));
   const G=polyDet(rows);n++;
   if(!G[6]){bad.push([X,"degree"]);continue;}gl=m(gl*G[6]);
   const {red,times,norm}=quotient(G,6);
   let W;
   for(const s of triples){
      const v=Y.map((_,i)=>red(sc(polyDet(s.map(j=>rows[j].filter((_,k)=>k!==i))),i%2?-1:1)));
      const guard=v.map(norm).find(d=>d!==0);
      if(guard){xc=m(xc*guard);W=v;break;}
   }
   if(!W){bad.push([X,"kernel"]);continue;}
   const f=(i,j,k,a)=>add(
       sc(times(times(W[i],W[j]),a[k]),m(Y[j]-Y[i])),
       sc(times(times(W[i],W[k]),a[j]),m(Y[i]-Y[k])),
       sc(times(times(W[j],W[k]),a[i]),m(Y[k]-Y[j])));
   const wnorm=W.map(norm);
   for(let e=0;e<4;e++){
      const v=triples.map(q=>norm(f(...q,T.map(r=>[r[e]])))).find(r=>r!==0);
      if(v){scores++;ns=m(ns*v);}else bad.push([X,"score",Y[e],wnorm]);
   }
   const pd=Y.map(y=>sc(H(Y.filter(z=>z!==y)),-1));
   const adv=id(4).map(i=>id(4).map(k=>add(...Y.map((_,j)=>sc(W[j],m(T[i][j]*pd[j][k]))))));
   // The cleared density numerator includes +delta^3 rho_0; only degrees 0,1,2 remain.
   const fs=triples.map(q=>id(3).map(k=>f(...q,adv.map(g=>g[k]))));
   const res=(u,v)=>{const z=[0],M=[[u[2],u[1],u[0],z],[z,u[2],u[1],u[0]],[v[2],v[1],v[0],z],[z,v[2],v[1],v[0]]];return polyDet(M,times);};
   let v=0;outer:for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){v=norm(res(fs[i],fs[j]));if(v)break outer;}
   if(v){dirty++;nd=m(nd*v);}else bad.push([X,"dirty",wnorm]);
 }
 return {p,roots,n,scores,dirty,lp,gl,xc,ns,nd,bad};
};
for (const [p,lp,gl,xc,ns,nd] of [[1373,932,227,297,813,1061],[653,619,335,2,11,622]]) {
 const r=run(p);
 assert(r);
 assert.deepEqual([r.n,r.scores,r.dirty,r.lp,r.gl,r.xc,r.ns,r.nd,r.bad],[5,20,5,lp,gl,xc,ns,nd,[]]);
 console.log(JSON.stringify(r));
}
