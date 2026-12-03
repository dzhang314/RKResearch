
function arithmetic(p){
 const mod=x=>((x%p)+p)%p;
 const inverse=Array(p).fill(0);
 for(let i=1;i<p;i++){let a=p,b=i,u=0,v=1;while(b){const q=Math.floor(a/b);[a,b,u,v]=[b,a-q*b,v,u-q*v];}if(a===1)inverse[i]=mod(u);}
 const div=(a,b)=>{const z=inverse[mod(b)];if(!z)throw Error("zero denominator");return mod(a*z);};
 const sum=a=>mod(a.reduce((x,y)=>x+y,0)),prod=a=>a.reduce((x,y)=>mod(x*y),1);
 const power=(x,n)=>{let r=1;for(;n>0;n>>=1,x=mod(x*x))if(n&1)r=mod(r*x);return r;};
 const ev=(a,x)=>a.reduceRight((r,y)=>mod(r*x+y),0);
 const dot=(a,b)=>sum(a.map((x,i)=>x*b[i]));
 const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return c;};
 const nd=a=>a.reduce((r,x)=>mul(r,[-x,1]),[1]);
 const J=a=>[0,...a.map((x,j)=>div(x,j+1))];
 const integ=(a,j=0)=>sum(a.map((x,k)=>div(x,j+k+1)));
 const fit=(x,y)=>x.reduce((f,t,i)=>{
  const e=nd(x.filter((_,j)=>j!==i)), w=div(y[i],ev(e,t));
  return e.map((z,j)=>mod(z*w+f[j]));
 },x.map(()=>0));
 const solve=(a,b)=>{
  const n=a[0].length;
  const E=a.map((r,i)=>[...r,...(Array.isArray(b[i])?b[i]:[b[i]])].map(mod));let pos=0;
  for(let j=0;j<n;j++){
   const k=E.findIndex((r,i)=>i>=pos&&r[j]);if(k<0)throw Error("singular");
   [E[pos],E[k]]=[E[k],E[pos]];
   const v=inverse[E[pos][j]];
   E[pos]=E[pos].map(x=>mod(v*x));
   for(let i=0;i<E.length;i++)if(i!==pos&&E[i][j]){const w=E[i][j];E[i]=E[i].map((x,k)=>mod(x-w*E[pos][k]));}
   pos++;
  }
  if(E.slice(n).some(x=>x.slice(n).some(Boolean)))throw Error("inconsistent");
  return E.slice(0,n).map(r=>Array.isArray(b[0])?r.slice(n):r[n]);
 };
 const dd=(c,a,b)=>{
  let u=0,v=0;
  for(let i=c.length-1;i>=0;i--){u=mod(u*a+v);v=mod(v*b+c[i]);}
  return u;
 };
 const half=div(1,2),k=div(3,4),a=half;
 const jac=[[1],[-2,4],[3,-15,15],[-4,36,-84,56],[5,-70,280,-420,210],[-6,120,-720,1800,-1980,792]];
 const jf=ev(jac[5],k);
 const dstar=(s,t,y)=>div((2*s-t)*y*y*(y-t),2*mod(s*t+(s*t-2*s-t*t+t)*y));
 const fixed=(tau,s,t,r,x)=>[tau,mod(s*tau),mod(t*tau),mod(r*tau),mod(x*tau),0,k,1];
 function cubic(tau,s,t,r,x){
   const F=fixed(tau,s,t,r,x);
   if(new Set(F).size<8||F.includes(a))return null;
   const ds=div(s*(2*s-t),2*(t-2)),dr=dstar(s,t,r),dx=dstar(s,t,x);
   const Q=nd(F);
   const M=[0,1,2,3,4].map(i=>{
      const del=nd(F.filter((_,j)=>j!==i));
      return [0,1,2,3].map(j=>mod((F[i]-a)*integ(del,j)));
   });
   const C=M[0].map((u,j)=>div(M[1][j]*ds+u*half,s-1));
   const row=(u,i,d)=>M[0].map((v,j)=>mod(-v*half+(u-1)*C[j]-M[i][j]*d));
   const H=[[0,1,2,3].map(j=>integ(Q,j)),row(r,3,dr),row(x,4,dx)];
   const coef=[...solve(H.map(x=>x.slice(0,3)),H.map(x=>-x[3])),1];
   const roots=[];
   for(let z=1;z<p;z++)if(z!==a&&!F.includes(z)&&ev(coef,z)===0)roots.push(z);
   return roots.length===3?roots:null;
 }
 function core(tau,s,t,r,x,z1,v,w,early=false){
   const T=[...fixed(tau,s,t,r,x).slice(0,6),z1,v,w,k,1];
   const indices=[...Array(11).keys()];
   const weighted=indices.map(i=>{const P=nd(T.filter((_,j)=>i!==j));const g=integ(P);return [mod(g*(T[i]-a)),div(g,ev(P,T[i]))];});
   const G0=weighted[0][0];if(weighted.some(x=>!x[0]))return null;
   const mass=weighted.map(x=>x[1]),G=weighted.map(x=>div(x[0],G0));
   const Y=T.map(u=>div(u,tau)),ds=div(s*(2*s-t),2*(t-2)),dr=dstar(s,t,r),dx=dstar(s,t,x);
   const slope=div(G[1]*ds+half,s-1),muY=mod(1+div(1,2*slope)),mu=mod(tau*muY);
   const D=y=>mod(-half+(y-1)*slope),d=G.slice(0,9).map((u,i)=>div(D(Y[i]),u));
   const doOld=div(t*t*(2*s-t),2*mod(4*s*t-6*s-3*t*t+4*t));
   if(!d[2]||!D(r)||!D(x)||mod(d[2]-doOld)===0)return null;
   const N=(y,h)=>mod((y-t)*h-div(y*(y-t)*(2*y-t),2*(t-2)));
   const F4=y=>prod([y,y-1,y-s,y-t]),g=z=>div(2*(t-2)*mod(s*t+(s*t-2*s-t*t+t)*z),t*t);
   const im=(y,h)=>[mod(F4(y)-g(r)*N(y,h)),mod((y-r)*N(y,h))],a1=im(x,d[4]),a2=im(0,d[5]);
   if(!mod(a1[0]*a2[1]-a1[1]*a2[0]))return null;
   const b=T[2],co=[0,0,0,div(t*t,3*power(tau,3)),div(-t,2*power(tau,4)),div(1,5*power(tau,5))];
   const gate=integ(mul(mul(nd(T.slice(6)),[-a,1]),co));
   const Ct=ev(co,b),C5=fit(T.slice(0,5),T.slice(0,5).map((u,i)=>mod(G[i]*ev(co,u))));
   const Pmu=ev(C5,mu),dk=mod(dd(C5,mu,b)*tau);
   if(!Ct||!Pmu)return null;
   const jacVal=(j,x)=>ev(jac[j],x);
   const Rsrc=[0,1,2,3,4].map(j=>{
     const y=fit(T.slice(0,9),T.slice(0,9).map((u,i)=>prod([G[i],u,jacVal(j,u)])));
     const dq=mod(dd(y,mu,b)*tau);
     return mod(-(Ct*dq-b*jacVal(j,b)*dk)*div((2*j+3)*(j+2),j+1));
   });
   const S0=x=>dot(Rsrc,Rsrc.map((_,i)=>jacVal(i,x)));
   const fifth=S0(a);
   const sig=div(muY-t+div(doOld*G[2],slope),Pmu);
   if(!sig||!jf)return null;
   const S=u=>mod(sig*S0(u));
   const rr=(u,i)=>mod((u-1)*(S(u)-div(S(k)*jacVal(5,u),jf))-div(prod([Ct,sig,tau,u-a,u-k,u-1,...T.slice(0,9).filter((_,j)=>i!==j&&j!==2).map(t=>mu-t)]),G0));
   const rv=rr(v,7),rw=rr(w,8);
   const ratio=u=>power(mod(4*(1-u)-1),2);
   if(!rw||ratio(v)===ratio(w))return null;
   const J0=u=>prod([half,power(1-u,2),power(u-a,2)]);
   const U0=u=>mod(J0(u)-div(prod([J0(k),u-1,jacVal(5,u)]),(k-1)*jf));
   const ar=u=>mod(div(power(prod([2,1-u,a-u,k-u]),2),3*half*half)-(ratio(w)-div(1,3))*U0(u));
   const last=mod(ar(v)*rw-ar(w)*rv);
   return [integ(nd(T)),mod(D(r)-G[3]*dr),mod(D(x)-G[4]*dx),gate,fifth,last];
 }
 return {mod,div,sum,prod,power,ev,dot,mul,nd,J,integ,fit,solve,dd,dstar,cubic,core,a,half,k,jf};
}
function modDecimals(p){
 const mod=d=>Number(BigInt(d)%BigInt(p));const {div}=arithmetic(p);
 return [div(mod("29894533200634665"),mod("100000000000000000")),div(mod("12835015820054212"),mod("10000000000000000"))];
}

const p=29, mod2=p*p, F=arithmetic(p), Q=arithmetic(mod2), x=[3,21,14,28,17,12];
const evaluate=([tau,s,x,z1,v,w])=>Q.core(tau,s,20,12,x,z1,v,w);
const f=evaluate(x);
if(!f||f.some(v=>v%p))throw Error("residue root check failed");
const cols=x.map((_,k)=>evaluate(x.map((v,i)=>v+(i===k?p:0))).map((v,i)=>F.mod((v-f[i])/p)));
const M=x.map((_,i)=>cols.map(c=>c[i]));
const correction=F.solve(M,f.map(v=>-v/p)),lift=x.map((v,i)=>v+p*correction[i]);
if(evaluate(lift).some(Boolean))throw Error("Hensel step failed");
console.log(JSON.stringify({x,f,M,correction,lift}));
