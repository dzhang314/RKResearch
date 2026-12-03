// Mate at 12: projective two-density cubic resultants on the fixed grid.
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
 const eq=(u,v)=>m(u-v)===0;
 const Dv=f=>f.slice(1).map((v,i)=>m(v*(i+1)));
 const paddedResultant=(f,g)=>{
   const rev=q=>[0,1,2,3].map(i=>q[3-i]??0);
   return det(Array.from({length:6},(_,i)=>{const q=rev(i<3?f:g),k=i%3;return Array.from({length:6},(_,j)=>q[j-k]??0);}));
 };
 for(const x of roots)for(const b of roots)if(x!==b){
   const pts=roots.filter(v=>v!==x&&v!==b),Y=[b,...pts];
   const hull=mul([0,1],H(Y)), base=[0,0,m(-b),1];
   const rp=Array.from({length:3},(_,k)=>[...Array(k).fill(0),...base]);
   const ders=rp.map(Dv),der2=ders.map((u,k)=>sub([0,...u],sc(hull,k===2?5:0)));
   const prim2=der2.map(J), L=prim2.map(v=>at(v,b));
   lp=m(lp*L[0]); if(!L[0])throw Error("origin guard");
   const bas1=[m(-L[1]*inv(L[0])),1,0],bas2=[m(-L[2]*inv(L[0])),0,1];
   const fit=(vv,y)=>[bas1,bas2].map(v=>m(vv.reduce((s,w,k)=>s+v[k]*at(w,y),0)));
   const W=pts.map(y=>fit(ders,y)), P=pts.map(y=>fit(rp,y)), Q=pts.map(y=>fit(prim2,y));
   const gates=[P,Q].map(G=>degdet(pts.map((y,i)=>[sc(W[i],m(y-b)),sc(W[i],m(y*(y-b))),G[i]])));
   const r=paddedResultant(...gates);count++;
   if(r)gp=m(gp*r);else bad.push([x,b,...gates]);
 }
 return {p,roots,count,gp,lp,bad};
};
for (const [p,gp,lp] of [[1373,1269,834],[653,330,643]]) {
 const r=run(p);
 assert(r);
 assert.deepEqual([r.count,r.gp,r.lp,r.bad],[20,gp,lp,[]]);
 console.log(JSON.stringify(r));
}
