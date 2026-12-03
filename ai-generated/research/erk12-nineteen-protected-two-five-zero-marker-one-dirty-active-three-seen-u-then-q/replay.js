// Active three-seen literal u7,q8,e9: symmetric actual dirty primitive reduction.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);},div=(x,y)=>m(m(x)*inv(y));
 const add=(...Q)=>Array.from({length:Math.max(...Q.map(q=>q.length))},(_,i)=>m(Q.reduce((s,q)=>s+(q[i]??0),0)));
 const mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;};
 const sc=(q,c)=>q.map(v=>m(v*c)),sub=(q,r)=>add(q,sc(r,-1)),at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0),
 J=q=>[0,...q.map((v,k)=>div(v,k+1))],H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]),id=n=>Array.from({length:n},(_,i)=>i);
 const rem=(q,d)=>{q=q.slice();const n=d.length-1;for(let i=q.length-1;i>=n;i--){const v=q[i];for(let j=0;j<=n;j++)q[i-n+j]=m(q[i-n+j]-v*d[j]);}return id(n).map(i=>q[i]??0);};
 const invShift=(d,a)=>{const n=d.length-1,q=Array(n).fill(0);q[n-1]=1;for(let i=n-2;i>=0;i--)q[i]=m(d[i+1]+a*q[i+1]);return sc(q,m(-inv(at(d,a))));};
 const D=[-1,20,-120,300,-330,132],roots=id(p).filter(i=>!at(D,i));if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 const Wp=div(-4,3),Dpoly=[0,0,div(7,3),div(-10,3),1],W0=x=>div(-m(pw(x,3))*m(3*x*x-15*x+20),12);
 const prim=(x,k)=>div(pw(x,k+1),k+1);
 let n=0,g=1,good=0,lq=1,lg=1,lh=1,ld=1,bad=[],summary={};
 for(const a0 of roots)for(const b0 of roots)if(a0!==b0)for(const c0 of roots)if(c0!==a0&&c0!==b0){
   const t=div(a0,2), a=div(b0,t),b=div(c0,t),Wq=W0(a),Da=m(pw(a,2)*pw(a-2,2)),Va=m(pw(a,2)*(2-a));
   if(!Wq||!Da){bad.push([a0,b0,c0,"Wq"]);continue;}
   const M4q=div(pw(a,5)-Wq,5), w4q=m(M4q-div(10*prim(a,3),3)+div(7*prim(a,2),3)-m(Wp*div(2*prim(a,2)-prim(a,3),4)));
   const Lq=div(w4q,Wq),Lb=div(m((b-2)*Lq),a-2);
   const Wb0=W0(b),Wb1=div(5*Da,4);
   const B4=div(pw(b,5)-Wb0,5);
   const f0=m(B4-div(10*prim(b,3),3)+div(7*prim(b,2),3)-m(Wp*div(2*prim(b,2)-prim(b,3),4))-m(Lb*Wb0));
   const f1=m(-div(Wb1,5)+m(Wp*div(Va,4))+Wq-at(Dpoly,a)-m(Lb*Wb1));
   if(!f1){bad.push([a0,b0,c0,"Qb",f0]);continue;} lq=m(lq*f1);
   const Qb=div(-f0,f1),Wb=m(Wb0+m(Wb1*Qb)),M4b=div(pw(b,5)-Wb,5);
   if(!Wb){bad.push([a0,b0,c0,"Wb"]);continue;}
   for(const x0 of roots){
      const y=div(x0,t);n++;
      const f=mul([0,1],H([2,a,b])),mp=at(J(f),y),mq=at(J([0,...f]),y),Ab=div(a*b,2),Bb=div((2-a)*(2-b),2);
      if(!mp||!mq||!m(2*mp-mq)){bad.push([a0,b0,c0,x0,"mask",mp,mq]);continue;}lg=m(lg*m(mq*m(2*mp-mq)));
      const rho=div(-m(Bb*m(2*mp-mq)),m(Ab*mq));
      const S=[2,div(1+rho,2)], P=[0,1];
      const A1=add(S,[3]), A2=add(P,sc(S,3),[2]),A3=add(sc(P,3),sc(S,2)),A4=sc(P,2);
      const mass5=(v,Q,M4)=>{
        const M=Array.from({length:4},(_,i)=>m((i===3?M4:prim(v,i+1))-m(Q*pw(a,i+1))));
        return add(sc(A1,M[3]),sc(A2,-M[2]),sc(A3,M[1]),sc(A4,-M[0]),[m(Q*pw(a,5))]);
      };
      const H5a=sc(sub(mass5(a,0,M4q),[prim(a,5)]),inv(Wq));
      const H5b=add([-1],sc(add(H5a,[1]),div(b-2,a-2)));
      const head=trimLocal(sub(sub(mass5(b,Qb,M4b),[prim(b,5)]),sc(H5b,Wb)));
      function trimLocal(q){q=q.slice();while(q.length&&!q.at(-1))q.pop();return q;}
      if(head.length!==2){bad.push([a0,b0,c0,x0,"P",head]);continue;}lh=m(lh*head[1]);
      const prod=div(-head[0],head[1]),sum=at(S,prod),d3=mul([-1,1],[prod,m(-sum),1]);
      const d0=at(d3,0),d2=at(d3,2);
      if(!d0||!d2){bad.push([a0,b0,c0,x0,"pole",prod,sum]);continue;}ld=m(ld*m(d0*d2));
      const K=div(m(mq*d2),2*Bb),in0=invShift(d3,0),in2=invShift(d3,2), invDen=rem(mul(mul(in0,in0),mul(in2,in2)),d3);
      const dt=poly=>m(-K*rem(mul(poly,invDen),d3)[2]);
      const pTap=div(K,-4*d2),dp=poly=>m(dt(poly)+m(pTap*at(poly,2)));
      const raw=[2,a,b], ww=[Wp,Wq,Wb];
      const Qx=raw.map(q=>{const f=mul([0,1],H(raw.filter(v=>v!==q)));return div(m(at(J(f),y)-dp(f)),at(f,q));});
      const gate=m(dt(Dpoly)+Qx.reduce((s,v,i)=>s+v*ww[i],0));
      if(gate){good++;g=m(g*gate);}else bad.push([a0,b0,c0,x0,"Aw",prod]);
   }
 }
 return {p,roots,n,good,g,lq,lg,lh,ld,nbad:bad.length,bad:bad.slice(0,8)};
};
for(const [p,g,lq,lg,lh,ld] of [[2753,2212,531,453,2033,1408],[2767,730,481,1140,479,1576]]) {
 const r=run(p); assert(r); assert.deepEqual([r.n,r.good,r.g,r.lq,r.lg,r.lh,r.ld,r.nbad],[300,300,g,lq,lg,lh,ld,0]); console.log(JSON.stringify(r));
}
