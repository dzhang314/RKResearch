// Active three-seen literal q7,u8,e9, all genuine cleared polynomial factors.
"use strict";
const assert = require("node:assert/strict");

const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let r=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error("nonunit");return pw(x,p-2);},div=(x,y)=>m(m(x)*inv(y));
 const add=(...Q)=>Array.from({length:Math.max(...Q.map(q=>q.length))},(_,i)=>m(Q.reduce((s,q)=>s+(q[i]??0),0)));
 const mul=(q,r)=>{const w=Array(q.length+r.length-1).fill(0);for(let i=0;i<q.length;i++)for(let j=0;j<r.length;j++)w[i+j]=m(w[i+j]+q[i]*r[j]);return w;};
 const sc=(q,c)=>q.map(v=>m(v*c)),sub=(q,r)=>add(q,sc(r,-1));
 const at=(q,x)=>q.reduceRight((s,v)=>m(s*x+v),0),J=q=>[0,...q.map((v,k)=>div(v,k+1))],H=ys=>ys.reduce((q,y)=>mul(q,[-y,1]),[1]), UH=[0,1];
 const prod=ys=>ys.reduce((r,y)=>m(r*y),1),idt=n=>Array.from({length:n},(_,i)=>i);
 const trace=(a,nodes,u)=>{const P=mul(UH,H(nodes)), f=at(J(P),a);return u?[at(J([0,...P]),a),m(-f)]:[f];};
 const utap=(i,sg)=>{const nodes=sg.filter(v=>v!==i);return sc(mul(UH,H(nodes)),m(-inv(m(i*prod(nodes.map(v=>i-v))))));};
 const trim=q=>{q=q.slice();while(q.length&&!q.at(-1))q.pop();return q;};
 const rem=(q,r)=>{q=q.slice();const k=r.length-1,iv=inv(r[k]);for(let i=q.length-1;i>=k;i--){const z=m(q[i]*iv);for(let j=0;j<=k;j++)q[i-k+j]=m(q[i-k+j]-z*r[j]);}return trim(q);};
 const gcd=(q,r)=>{q=trim(q);r=trim(r);while(r.length)[q,r]=[r,rem(q,r)];return sc(q,inv(q.at(-1)));};
 const det=M=>{M=M.map(r=>r.slice());let d=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];d=m(-d);}const h=M[i][i];d=m(d*h);for(let j=i+1;j<M.length;j++){const v=m(M[j][i]*inv(h));for(let k=i;k<M.length;k++)M[j][k]=m(M[j][k]-v*M[i][k]);}}return d;};
 const res=(f,g,n1,n2)=>{const rf=idt(n1+1).map(i=>f[n1-i]??0), rg=idt(n2+1).map(i=>g[n2-i]??0);return det(idt(n1+n2).map(i=>idt(n1+n2).map(j=>i<n2?(rf[j-i]??0):(rg[j-(i-n2)]??0))));};
 const D=[-1,20,-120,300,-330,132],roots=idt(p).filter(i=>!at(D,i));if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 let n=0,good=0,bad=[],lg5=1,lgm=1,lgK=1,rg=1,max=[0,0];
 for(const a0 of roots)for(const b0 of roots)if(a0!==b0)for(const c0 of roots)if(c0!==a0&&c0!==b0){
   const t=div(a0,2),z=div(b0,t),a=div(c0,t);
   if(a===1||z===1){bad.push([a0,b0,c0,"clock"]);continue;}
   const vars=[1,2,z], more=[1,2,z,a], del4=mul(UH,H(vars));
   const V6=m(z*z*m(2-z)),Ws=div(m(z*z)*m((z-1)*(3*z-7)),3),Wp=div(-4,3),Wq=div(-m(z*z*z)*m(3*z*z-15*z+20),12);
   if(!Wq){bad.push([a0,b0,c0,"Wq"]);continue;}
   const Q=vars.map(s=>{const h=mul([0,1],H(vars.filter(v=>v!==s)));return div(at(J(h),z),at(h,s));});
   const qp=div(m(Q[0]+m(V6*Q[2])),4), Lq=div(m(m(Q[2]*Ws)+m((Q[1]-qp)*Wp)),Wq),LA=div(m((a-2)*Lq),z-2);
   const Jz=div(m(Q.reduce((s,v,i)=>s+v*pw(vars[i],5),0)-div(pw(z,6),6)),Wq);
   const Ja=m(-1+div(m((Jz+1)*(a-2)),z-2));
   const S1=[m(z+3),1],S2=[m(3*z+2),m(z+3)],S3=[m(2*z),m(3*z+2)],S4=[0,m(2*z)];
   const g5=add(sc(S1,-inv(5)),[-Ja]),h5=add(sc(S1,div(pw(a,5),5)),sc(S2,-div(pw(a,4),4)),sc(S3,div(pw(a,3),3)),sc(S4,-div(pw(a,2),2)),[-div(pw(a,6),6)]);
   const l5=m(g5[1]*h5[0]-g5[0]*h5[1]);if(!l5){bad.push([a0,b0,c0,"g5-zero"]);continue;}lg5=m(lg5*l5);
   const Wnv=sc(h5,-1),B=vars.map(i=>mul(utap(i,vars),add(mul(trace(a,vars.filter(v=>v!==i),true),g5),sc(h5,inv(5)))));
   const Bu=add(sc(g5,trace(a,vars,false)[0]),sc(h5,inv(5)));
   for(const x0 of roots){
      const y=div(x0,t);n++;
      const m0=trace(y,[2,z,a],false)[0],m1=at(J(mul([0,0,1],H([2,z,a]))),y),md=m(m1-m0);
      if(!md){bad.push([a0,b0,c0,x0,"md"]);continue;}lgm=m(lgm*md);
      const K=sc([m(md+m0),m(-m0)], inv(1-a)); if(!K[1])bad.push([a0,b0,c0,x0,"m0"]);
      const V=sc(mul(K,[0,-a,1]),inv(md));
      const M1=sc(sub([0,0,1],V),inv(2)),M2=sc(sub([0,0,0,1],V),inv(3)),M3=sc(add([0,0,0,0,1],mul(V,[-2,1])),inv(4));
      const M4=add(sc(M3,z+3),sc(M2,-(3*z+2)),sc(M1,2*z));
      const Wu=add([0,0,0,0,0,1],sc(M4,-5),mul(V,[-3,1,1]));
      const Az=sc(add(mul(Wnv,del4),B[0],sc(mul(mul([-2,1],V),Bu),-1)),inv(m((z-2)*V6)));
      const Ap=sc(add(B[0],sc(Az,V6),mul(V,Bu)),inv(4));
      const Fa=trim(add(sc(Az,Ws),mul(Bu,Wu),sc(sub(B[1],Ap),Wp),sc(sub(B[2],Az),Wq),sc(mul(Wnv,del4),-LA)));
      const Qx=more.map(i=>mul(utap(i,more),trace(y,more.filter(v=>v!==i),true)));
      const Ax=vars.map((i,j)=>sc(mul(K,mul(UH,mul([-a,1],H(vars.filter(v=>v!==i))))),m(-inv(m([1,-4,V6][j]*prod(vars.filter(v=>v!==i).map(v=>i-v)))))));
      const Fx=trim(add(mul(g5,add(sc(Ax[2],Ws),sc(Wu,md),sc(sub(Qx[1],Ax[1]),Wp),sc(sub(Qx[2],Ax[2]),Wq))),mul(Wnv,Qx[3])));
      max=[Math.max(max[0],Fa.length-1),Math.max(max[1],Fx.length-1)];

      const divide=(f,h)=>{
        const v=f.slice(),d=h.length-1,u=Array(Math.max(1,v.length-d)).fill(0);
        for(let i=v.length-1;i>=d;i--){const c=v[i];u[i-d]=c;for(let j=0;j<=d;j++)v[i-d+j]=m(v[i-d+j]-h[j]*c);}
        if(v.some(Boolean))throw Error(JSON.stringify({a0,b0,c0,x0,f,h,v}));
        return trim(u);
      };
      const Af=divide(Fa,del4), Xf=divide(Fx,del4), g=res(Af,Xf,1,2);
      if(g){rg=m(rg*g);good++;}else bad.push([a0,b0,c0,x0,"resultant",Af,Xf]);
   }
 }
 return {p,roots,n,good,rg,max,lg5,lgm,nbad:bad.length,bad:bad.slice(0,4)};
};
for(const [p,rg,lg5,lgm] of [[2029,1887,532,508],[2753,697,1089,167],[2767,2304,1844,866]]) {
 const r=run(p); assert(r); assert.deepEqual([r.n,r.good,r.rg,r.max,r.lg5,r.lgm,r.nbad],[300,300,rg,[5,6],lg5,lgm,0]); console.log(JSON.stringify(r));
}
