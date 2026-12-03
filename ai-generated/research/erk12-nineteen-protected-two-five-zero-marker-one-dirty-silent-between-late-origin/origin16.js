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

 const Pp=Y.map(y=>m(y*prod(Y.filter(z=>z!==y).map(z=>y-z))));
 const b=Y.map((y,i)=>{const v=mul([0,1],H(Y.filter(z=>z!==y)));return at(J(s(mul([1,-1],v),inv(m((1-y)*Pp[i])))),1);});
 const res42=(f,g)=>{const rf=id(5).map(i=>f[4-i]??0), rg=id(3).map(i=>g[2-i]??0);return det(id(6).map(i=>id(6).map(j=>i<2?(rf[j-i]??0):(rg[j-(i-2)]??0))));};
 let n=0, g=1, piv=1,gp=1,bad=[];
 for(const l0 of X)for(const l1 of X)if(l0!==l1){
    const u=X.map(i=>m(t[i][l0]*W4[i]));
    const B=ker([u,u.map((v,i)=>m(v*Y[i])),X.map(i=>i===l0?0:m(t[i][l1]*m(W4[i]*(Y[i]-Y[l0]))))]);
    if(!B){bad.push([Y[l0],Y[l1],"rank"]);continue;}
    piv=m(piv*B.units);
    const U=B.U, prodU=X.map(i=>X.filter(j=>j!==i).reduce((v,j)=>mul(v,U[j]),[1]));
    for(const a of X)for(const d of X)if(a!==d){
       const A=m(1-Y[a]),D=m(1-Y[d]),den=m(m(b[a]*A*A)*Pp[a]),num=m(-m(b[d]*D)*Pp[d]);
       if(!den||!num){bad.push([Y[a],Y[d],"ratio"]);continue;} gp=m(gp*m(num*den));
       const k= m(num*inv(den)), c0=m(A*(D-1)),c1=m(m(A*A)*D+2*m(A*A)+m(A*D*D)-6*m(A*D)+2*m(D*D)),c2=m(m(A*D*D)*(A-1));
       const P=add(s(mul(U[d],U[d]),c0),s(mul(U[a],U[d]),m(c1*k)),s(mul(U[a],U[a]),m(c2*m(k*k))));
       for(const x of X)if(x!==a&&x!==d){
          n++;const f=add(...X.map(i=>s(prodU[i],t[x][i]))), r=res42(f,P);
          if(r)g=m(g*r);else bad.push([Y[l0],Y[l1],Y[a],Y[d],Y[x],"res",f,P]);
       }
    }
 }
 return {p,Y,n,g,piv,gp,nbad:bad.length,bad:bad.slice(0,4)};
};
for(const [p,g,piv,gp] of [[1373,895,929,447],[2029,1487,1695,1545]]) {
 const r=run(p); assert(r); assert.deepEqual([r.n,r.g,r.piv,r.gp,r.nbad],[1200,g,piv,gp,0]); console.log(JSON.stringify(r));
}
