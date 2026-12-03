// Last two former clean donors versus earliest two scores, fixed field only.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);};
 const mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;};
 const add=(...ps)=>Array.from({length:Math.max(...ps.map(q=>q.length))},(_,i)=>m(ps.reduce((s,q)=>s+(q[i]??0),0)));
 const s=(q,c)=>q.map(v=>m(v*c)),at=(q,x)=>q.reduceRight((v,t)=>m(v*x+t),0), J=q=>[0,...q.map((v,k)=>m(v*inv(k+1)))];
 const H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]),id=n=>Array.from({length:n},(_,i)=>i), prod=a=>a.reduce((v,w)=>m(v*w),1);
 const D=[-1,20,-120,300,-330,132],Y=id(p).filter(i=>!at(D,i));if(Y.length!==5||Y.includes(0)||Y.includes(1))return null;
 const X=id(5), F=[0,...D], G=Y.map(y=>at(J(F),y));
 const L=Y.map(y=>{const P=mul([0,1],H(Y.filter(z=>z!==y)));return J(s(P,inv(at(P,y))));});
 const t=Y.map(y=>L.map(f=>at(f,y))), W4=Y.map((y,i)=>inv(prod(Y.filter(v=>v!==y).map(v=>y-v))));
 const det=M=>{M=M.map(r=>r.slice());let d=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];d=m(-d);}const h=M[i][i];d=m(d*h);for(let j=i+1;j<M.length;j++){const v=m(M[j][i]*inv(h));for(let k=i;k<M.length;k++)M[j][k]=m(M[j][k]-v*M[i][k]);}}return d;};
 const res=(g,h,d)=>{const f=q=>Array.from({length:d+1},(_,i)=>q[d-i]??0);return det(id(2*d).map(i=>{const q=f(i<d?g:h),k=i%d;return id(2*d).map(j=>q[j-k]??0);}));};
 const ker=M=>{
   M=M.map(r=>r.slice());const piv=[];let units=1;
   for(let i=0,k=0;i<5&&k<3;i++){
      const j=id(3).find(j=>j>=k&&M[j][i]);if(j===undefined)continue;
      [M[j],M[k]]=[M[k],M[j]];units=m(units*M[k][i]);M[k]=s(M[k],inv(M[k][i]));piv.push(i);
      for(let r=0;r<3;r++)if(r!==k)M[r]=add(M[r],s(M[k],-M[r][i]));
      k++;
   }
   if(piv.length!==3)return null;
   const free=X.filter(j=>!piv.includes(j));
   const U=X.map(j=>free.map(k=>piv.includes(j)?m(-M[piv.indexOf(j)][k]):j===k?1:0));
   return {U,units};
 };
 let n=0, good=0, pu=1,pr=1, bad=[];
 for(const a of X)for(const b of X)if(a!==b){
    const row=X.map(i=>m(t[i][a]*W4[i]));
    const B=ker([row,row.map((v,i)=>m(v*Y[i])),X.map(i=>i===a?0:m(t[i][b]*m(W4[i]*(Y[i]-Y[a]))))]);
    if(!B){bad.push([Y[a],Y[b],"rank"]);continue;}pu=m(pu*B.units);
    const U=B.U,RP=X.map(i=>X.filter(j=>j!==i).reduce((v,j)=>mul(v,U[j]),[1]));
    for(const x of X)for(const y of X)if(x!==y){
       n++;
       const f=add(...X.map(i=>s(RP[i],t[x][i])));
       const g=add(...X.map(i=>s(RP[i],m((Y[i]-Y[x])*m(G[x]*t[y][i]-G[y]*t[x][i])))));
       const d=res(f,g,4);
       if(d){good++;pr=m(pr*d);}else bad.push([Y[a],Y[b],Y[x],Y[y],f,g,U]);
    }
 }
 return {p,Y,n,good,pu,pr,gb:prod(G),bad};
};
for (const [p,pu,pr,gb] of [[1373,929,68,308],[2029,1695,1806,132]]) {
 const r=run(p);
 assert(r);
 assert.deepEqual([r.n,r.good,r.pu,r.pr,r.gb,r.bad],[400,400,pu,pr,gb,[]]);
 console.log(JSON.stringify(r));
}
