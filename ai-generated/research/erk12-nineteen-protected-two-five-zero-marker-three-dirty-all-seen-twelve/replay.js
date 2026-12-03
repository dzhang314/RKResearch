// One prior dirty peer: fixed projective resultant on two actual densities.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const inv=x=>{x=m(x);if(!x)throw Error("zero inverse");return pw(x,p-2);};
 const mul=(u,v)=>{const w=Array(u.length+v.length-1).fill(0);for(let i=0;i<u.length;i++)for(let j=0;j<v.length;j++)w[i+j]=m(w[i+j]+u[i]*v[j]);return w;};
 const add=(...ps)=>Array.from({length:Math.max(...ps.map(a=>a.length))},(_,i)=>m(ps.reduce((s,v)=>s+(v[i]??0),0)));
 const sc=(a,k)=>a.map(v=>m(v*k)),sub=(a,b)=>add(a,sc(b,-1));
 const at=(u,x)=>u.reduceRight((a,b)=>m(a*x+b),0), J=a=>[0,...a.map((v,k)=>m(v*inv(k+1)))];
 const H=a=>a.reduce((r,x)=>mul(r,[-x,1]),[1]);
 const perms=(arr)=>arr.length===1?[arr]:arr.flatMap((v,i)=>perms(arr.filter(w=>w!==v)).map(r=>[v,...r]));
 const degdet=M=>{let n=[0];for(const ps of perms([0,1,2])){let v=[1],sgn=1;for(let i=0;i<3;i++){v=mul(v,M[i][ps[i]]);for(let j=i+1;j<3;j++)if(ps[i]>ps[j])sgn=-sgn;}n=add(n,sc(v,sgn));}return n;};
 const det=M=>{M=M.map(r=>r.slice());let v=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];v=m(-v);}const h=M[i][i];v=m(v*h);for(let j=i+1;j<M.length;j++){const q=m(M[j][i]*inv(h));for(let t=i;t<M.length;t++)M[j][t]=m(M[j][t]-q*M[i][t]);}}return v;};
 const D=[-1,20,-120,300,-330,132],roots=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i));if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;

 let count=0, gp=1, lp=1, bad=[];
 const paddedResultant=(f,g,d)=>{
   const rev=q=>Array.from({length:d+1},(_,i)=>q[d-i]??0);
   return det(Array.from({length:2*d},(_,i)=>{const q=rev(i<d?f:g),k=i%d;return Array.from({length:2*d},(_,j)=>q[j-k]??0);}));
 };
 for(const x of roots){
   const Y=roots.filter(v=>v!==x);
   const T=H(Y), Lag=Y.map(y=>{const v=mul([0,1],H(Y.filter(z=>z!==y)));return J(sc(v,inv(at(v,y))));});
   const L=Lag.map(F=>at(F,x));
   if(L.some(v=>!v))throw Error("pivot");
   for(const v of L) lp=m(lp*v);
   const W=Y.map((y,i)=>inv(m(L[i]*Y.filter(z=>z!==y).reduce((s,z)=>m(s*(y-z)),1))));
   const gates=[0,1].map(k=>{
     const M=Y.map((y,i)=>Y.reduce((sum,z,j)=>add(sum,sc([1,z],m(W[j]*pw(z,k)*at(Lag[j],y)))),[0]));
     return M.reduce((sum,v,i)=>add(sum,sc(mul(v,Y.filter((_,j)=>j!==i).reduce((f,z)=>mul(f,[1,z]),[1])),L[i])),[0]);
   });
   const r=paddedResultant(...gates,4); count++;
   if(r)gp=m(gp*r);else bad.push([x,gates]);
 }
 return {p,roots,count,gp,lp,bad};
};
for (const [p,gp,lp] of [[1373,568,932],[653,119,619]]) {
 const r=run(p);
 assert(r);
 assert.deepEqual([r.count,r.gp,r.lp,r.bad],[5,gp,lp,[]]);
 console.log(JSON.stringify(r));
}
