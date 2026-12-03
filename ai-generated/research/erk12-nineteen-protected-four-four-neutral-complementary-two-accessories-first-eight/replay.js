'use strict';
// 20 ordered fixed-p/other-positive-Q choices at each split place.
const run=q=>{
 const m=x=>(x%q+q)%q;
 const pw=(x,n)=>{let r=1;for(x=m(x);n;n=Math.floor(n/2),x=m(x*x))if(n%2)r=m(r*x);return r;};
 const inv=x=>{x=m(x);if(!x)throw Error('nonunit');return pw(x,q-2);};
 const trim=f=>{f=f.map(m);while(f.length&&!f.at(-1))f.pop();return f;};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0)+(b[i]??0)));
 const sc=(f,a)=>trim(f.map(x=>m(x*a)));
 const sub=(a,b)=>add(a,sc(b,-1));
 const mul=(f,g)=>{if(!f.length||!g.length)return [];
  const a=Array(f.length+g.length-1).fill(0);f.forEach((x,i)=>g.forEach((y,j)=>a[i+j]=m(a[i+j]+x*y)));return trim(a);};
 const div=(f,g)=>{if(!g.length)throw Error('zero divisor');f=[...f];let a=[];
  while(f.length>=g.length){const j=f.length-g.length,b=m(f.at(-1)*inv(g.at(-1)));
   a[j]=b;f=sub(f,[...Array(j).fill(0),...sc(g,b)]);}
  return [trim(Array.from(a,v=>v??0)),f];};
 const rem=(f,g)=>div(f,g)[1], at=(f,a)=>f.reduceRight((v,x)=>m(x+v*a),0);
 const J=f=>[0,...f.map((a,i)=>m(a*inv(i+1)))];
 const ex=(f,g)=>{let p=[1],u=[];
  while(g.length){const [b,r]=div(f,g);[p,u]=[u,sub(p,mul(b,u))];[f,g]=[g,r];}return [f,p];};
 const det=M=>{let d=1;
  for(let i=0;i<M.length;i++){let k=i;while(k<M.length&&!M[k][i])k++;if(k===M.length)return 0;
   if(k!==i){[M[k],M[i]]=[M[i],M[k]];d=m(-d);}const h=M[i][i];d=m(d*h);
   for(let j=i+1;j<M.length;j++){const v=m(M[j][i]*inv(h));for(let k=i;k<M.length;k++)M[j][k]=m(M[j][k]-v*M[i][k]);}}
  return d;};
 const res=(f,g)=>{const a=f.length-1,b=g.length-1,f0=[...f].reverse(),g0=[...g].reverse();
  return det(Array.from({length:a+b},(_,i)=>Array.from({length:a+b},(_,j)=> i<b?(f0[j-i]??0):(g0[j-i+b]??0))));};
 const D=[-1,20,-120,300,-330,132];
 const roots=Array.from({length:q},(_,i)=>i).filter(x=>!at(D,x));
 if(roots.length!==5||!m(132)||roots.includes(0)||roots.includes(1))throw Error('not split');
 const harmonic=[0,0,2,-1], d=[0,0,4,-4,1];
 let n=0,prodT=1,prodP=1,prodK=1,prodR=1,prodO=1,prodZe=1,prodCent=1,prodGate=1,nGate=0;const bad=[];
 for(const p of roots)for(const z of roots)if(p!==z){
  n++;const t=m(p*inv(2));
  const unscaled=roots.filter(a=>a!==p&&a!==z).reduce((f,a)=>mul(f,[-a,t]),[1]);
  const P1=at(unscaled,1), P=sc(unscaled,inv(P1)), kap=at(P,2);
  const T=sc(sub(P,harmonic),inv(kap));
  if(T.length!==4||at(T,2)!==1)throw Error(JSON.stringify([p,z,'T']));
  const [L,loss]=div(add([7,-10,3],T),[6,-3]);
  if(loss.length||L.length>3)throw Error(JSON.stringify([p,z,'L']));
  const [g,inv0]=ex(P,T);
  if(g.length!==1)throw Error(JSON.stringify([p,z,'P/T']));
  const ip=sc(inv0,inv(g[0]));
  function reducedGate(f, modelDegree){
   const Phi=J(f), M0=rem(sc(mul(Phi,ip),-1),T);
   const M=add(M0,sc(T,m(at(Phi,2)*(1+3*at(L,2))*inv(4)-at(M0,2))));
   if(M.length>modelDegree+1)throw Error(JSON.stringify([p,z,'M degree']));
   const [E,rest]=div(add(Phi,mul(P,M)),T);
   if(rest.length||E.length!==modelDegree+1)throw Error(JSON.stringify([p,z,'E degree']));
   return [E,M,Phi,m(3*at(Phi,2)*inv(4))];
  }
  const A=reducedGate(d,2),B=reducedGate([0,...d],3), R=res(A[0],B[0]);
  const e=m(z*inv(t));
  const zero=m(at(B[1],0)-e*at(A[1],0)),Te=at(T,e);
  if(!zero||!Te)bad.push([p,z,'new guarding',zero,Te]);else{prodO=m(prodO*zero);prodZe=m(prodZe*Te);}
  const Ez=sub(B[0],sc(A[0],e));
  if(Ez.length!==4)throw Error('Ez degree');
  for(const a of roots){
   const x=m(a*inv(t)),Cent=m(at(B[2],x)-e*at(A[2],x)),JJ=at(J(A[2]),x);
   if(!Cent)bad.push([p,z,a,'centroid']);else prodCent=m(prodCent*Cent);
   const Gate=sub(sc(A[0],Cent),sc(mul([-e,1],[-2,1]),kap*JJ));
   if(Gate.length!==3){bad.push([p,z,a,'leader',Gate]);continue;}
   const GG=res(Ez,Gate);nGate++;
   if(!GG)bad.push([p,z,a,'gate',Ez,Gate]);else prodGate=m(prodGate*GG);
  }
  if(!R)throw Error(JSON.stringify([p,z,'resultant']));
  prodT=m(prodT*T[3]);prodP=m(prodP*P1);prodK=m(prodK*kap);prodR=m(prodR*R);
 }
 return {q,n,prodP,prodK,prodT,prodR,prodO,prodZe,prodCent,prodGate,nGate,bad};
};
for(const [q,expected] of [[1373,[49,76,152,962,234,874,611,452]],[2029,[676,1828,1200,918,1607,484,1505,159]]]){
 const r=run(q), seen=[r.prodP,r.prodK,r.prodT,r.prodR,r.prodO,r.prodZe,r.prodCent,r.prodGate];
 if(r.n!==20||r.nGate!==100||r.bad.length||seen.join()!==expected.join())throw Error(JSON.stringify(r));
 console.log(JSON.stringify(r));
}
