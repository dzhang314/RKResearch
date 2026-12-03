"use strict";
// Split-prime arithmetic in a quadratic-times-cubic quotient.
const run=p=>{
 const m=x=>(x%p+p)%p,pw=(x,n)=>{let z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const inv=x=>{x=m(x);if(!x)throw Error("zero invert");return pw(x,p-2);};
 const mul=(u,v)=>{let w=Array(u.length+v.length-1).fill(0);for(let i=0;i<u.length;i++)for(let j=0;j<v.length;j++)w[i+j]=m(w[i+j]+u[i]*v[j]);return w;};
 const add=(...ps)=>Array.from({length:Math.max(...ps.map(a=>a.length))},(_,i)=>m(ps.reduce((s,v)=>s+(v[i]??0),0)));
 const sc=(a,k)=>a.map(v=>m(v*k)),sub=(a,b)=>add(a,sc(b,-1));
 const at=(u,x)=>u.reduceRight((a,b)=>m(a*x+b),0), J=a=>[0,...a.map((v,k)=>m(v*inv(k+1)))];
 const H=a=>a.reduce((r,x)=>mul(r,[-x,1]),[1]);
 const perms=(arr)=>arr.length===1?[arr]:arr.flatMap((v,i)=>perms(arr.filter(w=>w!==v)).map(r=>[v,...r]));
 const degdet=M=>{let n=[0];for(const ps of perms([0,1,2])){let v=[1],sgn=1;for(let i=0;i<3;i++){v=mul(v,M[i][ps[i]]);for(let j=i+1;j<3;j++)if(ps[i]>ps[j])sgn=-sgn;}n=add(n,sc(v,sgn));}return n;};
 const det=M=>{M=M.map(r=>r.slice());let v=1;for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;if(k!==i){[M[k],M[i]]=[M[i],M[k]];v=m(-v);}const h=M[i][i];v=m(v*h);for(let j=i+1;j<M.length;j++){const q=m(M[j][i]*inv(h));for(let t=i;t<M.length;t++)M[j][t]=m(M[j][t]-q*M[i][t]);}}return v;};
 const D=[-1,20,-120,300,-330,132], roots=Array.from({length:p},(_,i)=>i).filter(i=>!at(D,i)); if(roots.length!==5||roots.includes(0)||roots.includes(1))return null;
 let n=0, good=0,pd=1,pc=1,pu=1,pn=1;
 let status={zdeg:0,gdeg:0,cross:0,uDen:0,last:0,ok:0},bad=[];
 for(const x of roots)for(const pp of roots)if(x!==pp){
   const all=roots.filter(y=>y!==x), os=all.filter(y=>y!==pp),t=m(pp*inv(2)),ti=inv(t), O=os.map(a=>m(a*ti));
   const I=at(J(mul([0,1],H(all))),x);
   const K=new Map(os.map(a=>[m(a*ti),m(at(J(mul([0,1],H([...all.filter(v=>v!==a),pp]))),x)*inv(I))]));
   if([...K.values()].some(v=>!v))throw Error("K");
   const R3=H(O), lam=at(R3,1), H2=add([-R3[0],-R3[0]-R3[1],1],[0,0,lam]); if(!lam)throw Error("t");
   const T=a=>{const [b,d]=O.filter(x=>x!==a);return [m(a*b*d),m(a*(b*d-b-d))];};
   for(const A of O)for(const B of O)if(A!==B){
      const Q=add(sc(H2,2*(A-B)*K.get(A)*K.get(B)),sc(mul([2,-1],T(B)),(2-A)*K.get(A)),sc(mul([2,-1],T(A)),(B-2)*K.get(B)));
      const a=m(1-t*A),b=m(1-t*B),[c,d]=all.filter(y=>y!==m(A*t)&&y!==m(B*t)).map(y=>m(1-y));
      const Y=[a,b,c,d], pts=[a,c,d], kbad=(reason,j)=>{n++;status[reason]++;bad.push([x,pp,A,B,j,reason]);};
      if(!Q[2]){for(let j=0;j<3;j++)kbad("zdeg",j);continue;}
      const Mat=pts.map(y=>[0,1,2].map(k=>[pw(y,k+1),m(-pw(y,k)*m((3+k)*y-(2+k)*b))]));
      const G=degdet(Mat);if(!G[3]){for(let j=0;j<3;j++)kbad("gdeg",j);continue;}
      pd=m(pd*G[3]);
      const redG=[0,1,2].map(i=>m(-G[i]*inv(G[3])));
      const GP=[[1,0,0],[0,1,0],[0,0,1]];for(let j=3;j<=4;j++){const q=GP[j-1];GP.push([m(q[2]*redG[0]),m(q[0]+q[2]*redG[1]),m(q[1]+q[2]*redG[2])]);}
      const norm3=a=>{const M=[0,1,2].map(j=>[0,1,2].map(k=>m(a.reduce((s,v,i)=>s+v*GP[i+j][k],0))));return det(M);};
      let R=null;
      outer:for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
        let r=[0,1,2].map(k=>{const l=(k+1)%3,h=(k+2)%3;return sub(mul(Mat[i][l],Mat[j][h]),mul(Mat[i][h],Mat[j][l]));});
        const q=r.map(norm3).find(v=>v);
        if(q){pc=m(pc*q);R=r;break outer;}
      }
      if(!R){for(let j=0;j<3;j++)kbad("cross",j);continue;}
      const c0=y=>add(...R.map((a,i)=>sc(a,m(pw(y,i+1)*m((3+i)*y-(2+i)*b)))));
      const w=Y.map(c0);
      const IY=Y.map(yi=>{const u=Y.filter(x=>x!==yi);return sc(J(mul([0,1],H(u))),inv(m(yi*at(H(u),yi))));});
      const IM=Y.map(y=>IY.map(P=>at(P,y)));
      const L=m(-Q[1]*inv(Q[2])), D0=m(-Q[0]*inv(Q[2]));
      const elm=x=>[m(x),0], pm=(u,v)=>[m(u[0]*v[0]+m(u[1]*v[1])*D0),m(u[0]*v[1]+u[1]*v[0]+m(u[1]*v[1])*L)],
      pa=(u,v)=>[m(u[0]+v[0]),m(u[1]+v[1])], ps=(u,v)=>[m(u[0]-v[0]),m(u[1]-v[1])], pk=(u,k)=>[m(u[0]*k),m(u[1]*k)], Z=[0,1],
      pe=u=>u.reduceRight((r,c)=>pa(pm(r,Z),elm(c)),elm(0)), pn2=u=>pm([m(u[0]+u[1]*L),m(-u[1])],u)[0];
      const U=pe(mul([2,-1],T(A))), V=pk(pe(H2),2*K.get(A)), den=ps(V,U), num=ps(pk(V,A),pk(U,2));
      const zero=()=>[0,0,0,0,0,0], fa=(u,v)=>u.map((x,i)=>m(x+v[i])), fk=(u,k)=>u.map(v=>m(v*k)),
      fm=(u,v)=>{const r=zero();
        for(let i=0;i<6;i++)if(u[i])for(let j=0;j<6;j++)if(v[j]){
          const z=(i%2)+(j%2),G=GP[(i>>1)+(j>>1)],c=m(u[i]*v[j]);
          for(let k=0;k<3;k++)if(G[k]){if(z<2)r[2*k+z]=m(r[2*k+z]+c*G[k]);else {r[2*k]=m(r[2*k]+m(c*G[k])*D0);r[2*k+1]=m(r[2*k+1]+m(c*G[k])*L);}}
        } return r;};
      const from2=(a,f)=>{let r=zero();for(let k=0;k<3;k++)for(let l=0;l<2;l++)r[2*k+l]=m((a[k]??0)*f[l]);return r;};
      const norm6=a=>det(Array.from({length:6},(_,j)=>{let b=zero();b[j]=1;return fm(a,b);}));
      const w6=w.map(a=>from2(a,elm(1)));
      for(let j=0;j<3;j++){
        const opt=j===2?[ps(den,pk(num,t)),den]:[ps(elm(1),pk(j===0?elm(1):Z,t)),elm(1)];
        if(j===2){const v=pn2(den);if(!v){kbad("uDen",j);continue;}pu=m(pu*v);}
        const [d0,d1]=opt;
        const dif=Y.map(y=>ps(pk(d1,y),d0));
        const Cleared=w.map((v,i)=>from2(v,dif.filter((_,j)=>j!==i).reduce(pm,elm(1))));
        const q=IM.map(row=>row.reduce((a,u,i)=>fa(a,fk(Cleared[i],u)),zero()));
        const f=(i,j,k)=>fa(fa(fk(fm(fm(w6[i],w6[j]),q[k]),Y[j]-Y[i]),fk(fm(fm(w6[i],w6[k]),q[j]),Y[i]-Y[k])),fk(fm(fm(w6[j],w6[k]),q[i]),Y[k]-Y[j]));
        let norms=[norm6(f(0,1,2)),norm6(f(0,1,3)),norm6(f(0,2,3)),norm6(f(1,2,3))];
        const norm=norms.find(v=>v!==0);
        if(!norm){kbad("last",j);continue;}n++;good++;status.ok++;pn=m(pn*norm);
      }
   }
 }
 return {p,n,good,pd,pc,pu,pn,status,bad:bad.slice(0,24)};
}; for(const [p,e] of [[1373,[456,1179,847,1134]],[653,[282,574,195,58]]]) {
 const r=run(p);
 if(!r||r.n!==360||r.good!==360||r.bad.length||[r.pd,r.pc,r.pu,r.pn].some((x,i)=>x!==e[i])) throw Error(`bad dirty receipt ${p}: ${JSON.stringify(r)}`);
 console.log(JSON.stringify(r));
}
