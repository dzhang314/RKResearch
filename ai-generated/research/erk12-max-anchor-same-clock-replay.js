
function testPrime(p){
 const mod=x=>((x%p)+p)%p,c=x=>[mod(x)],X=[0,1],P=(a,n)=>{let r=1;a=mod(a);while(n){if(n&1)r=mod(r*a);a=mod(a*a);n>>=1;}return r;},
 inv=x=>{if(mod(x)===0)throw Error("bad pole");return P(x,p-2);};
 const canon=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a;};
 const add=(a,b)=>canon(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)+(b[i]||0))));
 const mul=(a,b)=>{if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]+a[i]*b[j]);return canon(r)};
 const sc=(a,b)=>mul(a,c(b)),sub=(a,b)=>add(a,sc(b,-1));
 const ev=(a,x)=>a.reduceRight((s,y)=>mod(s*x+y),0);
 const dp=(a,b)=>{a=[...a];let q=Array(Math.max(0,a.length-b.length+1)).fill(0);if(!b.length)throw Error("0 polynomial");
  const k=inv(b[b.length-1]);while(a.length>=b.length){let j=a.length-b.length,w=mod(a[a.length-1]*k);q[j]=w;
    for(let i=0;i<b.length;i++)a[j+i]=mod(a[j+i]-w*b[i]);a=canon(a);
  }return [canon(q),a];
 };
 const quot=(a,b)=>{const [q,r]=dp(a,b);if(r.length)throw Error("nonexact "+r);return q;};
 const gcd=(a,b)=>{while(b.length){let [q,r]=dp(a,b);[a,b]=[b,r];}return a.length?sc(a,inv(a[a.length-1])):[];};

 const h=inv(2),xh=sub(X,c(h)),xm=sub(X,[1]),Q=add(mul(X,xm),c(inv(5))),D0=[-1,20,-120,300,-330,132].map(mod);
 const Z=Array.from({length:p},(_,j)=>j).filter(j=>!ev(D0,j)),out=[];
 for (const z of Z) {
  const F=[0,...D0.map((a,i)=>mod(a*P(z,i+1)))];
  const [A=0,B=0]=dp(F,Q)[1],K=add(sc(xh,5*(2*A+B)),c(B*h));
  const J=quot(F,mul(X,xm));
  const Ab=quot(sub(J,sc(mul(mul(mul(X,xm),xh),K),50)),Q);
  const Qd=quot(add(mul(sub(sc(X,2),[1]),F),sc(mul(mul(mul(mul(mul(X,X),X),mul(xm,xm)),xm),K),25)),mul(mul(X,xm),Q));
  // ring arrays in D, represented by degree at most 2 after reduction.
  const U=(a,b)=>dp(mul(a,b),Qd)[1];
  const R=(...v)=>v.reduce(add,[]);
  const O=arr=>dp(arr,Qd)[1];
  const Pm=[sc([1,p-1],Ab[0]),sc([1,p-1],Ab[1]),sc([1,p-1],Ab[2])];
  // M_raw(X,D)=(1-D) A_base(X)-25(X-D)K(X).
  const N= [O(add(Pm[0],sc(X,25*K[0]))),
            O(add(Pm[1],add(c(-25*K[0]),sc(X,25*K[1])))),
            O(add(Pm[2],c(-25*K[1])))];
  // H_raw=(7-5D) X^2+(-6+3D) X + D.
  const H=[X,[mod(-6),3],[7,mod(-5)]];
  const zero=[];
  const M=[[N[2],N[1],N[0],zero],
           [zero,N[2],N[1],N[0]],
           [H[2],H[1],H[0],zero],
           [zero,H[2],H[1],H[0]]];
  const det = m=>{if(m.length===1)return m[0][0];return R(...m[0].map((v,j)=>sc(U(v,det(m.slice(1).map(row=>row.filter((_,k)=>k!==j)))),j%2?-1:1)));};
  const re=det(M),res=gcd(re,Qd),gLead=gcd(H[2],Qd),gDen=gcd(xm,Qd);

 const kh=ev(K,h);
 const kd=O(K), Uhd=O(sub(X,c(h)));
 const nuD=sc(Uhd,2), deD=sc(kd,25); // δ λ = nuD/deD.
 const u = (a,b)=>R(a,sc(b,-1));
 // s_lambda F - X^2(X-1)^2 [5X^2-(2+6D)X+3D], cleared 25K(D).
 const SL=Array.from({length:7},(_,i)=>sc(nuD,F[i]||0));
 const basep=mul(mul(X,X),mul(xm,xm));
 const eZ=[sc(X,3),[mod(-2),mod(-6)],c(5)];
 for(let i=0;i<=4;i++) for(let j=0;j<=2;j++)SL[i+j]=u(SL[i+j],sc(U(deD,eZ[j]),basep[i]||0));
 const rd=(a,k)=>{const out=Array(a.length-1).fill([]);a=a.map(x=>x.slice());
   for(let i=a.length-1;i>=1;i--){out[i-1]=a[i];a[i-1]=R(a[i-1],U(k,a[i]));}
   if(a[0].length)throw Error("bad division "+a[0]);return out;};
 const CL=rd(rd(rd(SL,c(0)),c(1)),X);
 // C_R=(1-d)(25K(d))*C_R_same.
 const Z1=[1,p-1];
 const CR=N.map((a,i)=>U(nuD,a));
 const xx=mul(X,sub([1],X));
 for(let i=0;i<3;i++)CR[i]=u(CR[i],sc(U(Z1,kd),125*(xx[i]||0)));
 const ffactor=[R(sc(X,3),[1]),c(5)].map((a,i)=>i===0?sc(a,-1):a);
 const gfactor=[sc(X,-1),[1]];
 for(let i=0;i<2;i++)for(let j=0;j<2;j++)CR[i+j]=R(CR[i+j],sc(U(kd,U(ffactor[i],gfactor[j])),25));
 const HRaw=rd(CR,X);
 function resSylv(a,b) {
   let l=a.length-1,r=b.length-1; const n=l+r, rows=[];
   for(let i=0;i<n;i++){
     let t=i<r?a:b,off=i<r?i:i-r;
     rows.push(Array.from({length:n},(_,j)=>t[t.length-1-(j-off)]??[]));
   }return det(rows);
 }
 const rC=resSylv(CL,Q.map(c));
 const at=(a,x)=>a.reduceRight((y,v)=>R(v,sc(y,x)),[]);
 const lD=gcd(Qd,kd), lCL=gcd(Qd,CL[3]), lQ=gcd(Qd,rC), gHalf=gcd(Qd,at(CL,h)), lHR=gcd(Qd,HRaw[1]), gHRd=gcd(Qd,R(U(HRaw[1],X),HRaw[0]));

 const hd=sc(X,h), hd0=add(c(h),sc(X,-1));
 const HH=[u(U(hd0,CL[1]),U(hd,R(CL[2],CL[3]))),
           u(U(hd0,CL[2]),U(hd,CL[3])),
           U(hd0,CL[3])];
 const rLL=resSylv(CL,HH),gLL=gcd(Qd,rLL);
 // Mixed-status cross-check at the unique fresh raw clock f=-HRaw[0]/HRaw[1].
 // Evaluate in e with denominators cleared.  n=-HRaw[0], m=HRaw[1].
 const num=sc(HRaw[0],-1),den=HRaw[1];

const nd=u(num,U(X,den));
const denR=u(sc(U(Z1,U(num,u(den,num))),5),U(u(sc(num,5),U([1,3],den)),nd));
const tt=[sc(X,3),[mod(-2),mod(-6)],[5]], nn=[hd,sc(add(X,c(h)),-1),[1]];
const Gmix=tt.map((x,i)=>R(U(U(nd,nd),x),sc(U(denR,nn[i]),2)));
 const rMix=resSylv(CL,Gmix),gMix=gcd(Qd,rMix);

function bigprod(a,b) {
 if(!a.length||!b.length)return [];
 const zz=Array(a.length+b.length-1).fill([]);
 a.forEach((v,i)=>b.forEach((w,j)=>zz[i+j]=R(zz[i+j],U(v,w))));
 return zz;
}
function bigadd(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>R(a[i]??[],b[i]??[]))}
function ground(a){return a.map(c)}
function ringInv(x) {
 let r=Qd,s=x,v=[],w=[1];
 while(s.length){
  const [q,t]=dp(r,s);
  [r,s]=[s,t];[v,w]=[w,sub(v,U(q,w))];
 }
 if(r.length!==1) throw Error("nonunit "+x);
 return sc(v,inv(r[0]));
}
function remInX(x,y) {
 x=x.map(a=>a.slice());const lead=ringInv(y[y.length-1]);
 while(x.length&&x.at(-1).length===0)x.pop();
 while(x.length>=y.length){
   const off=x.length-y.length, v=U(x.at(-1),lead);
   for(let i=0;i<y.length;i++)x[off+i]=u(x[off+i],U(v,y[i]));
   while(x.length&&x.at(-1).length===0)x.pop();
 }
 return x;
}
function homAt(a,n,d){
 let v=[],p=[1];
 for(let j=a.length-1;j>=0;j--){v=R(U(n,v),U(p,a[j]));p=U(p,d);}
 return v;
}
const DL=bigprod(bigprod([sc(X,-1),[1]],ground(mul(Q,mul(X,xm)))),ground(sc(K,125)));
const liveEq=bigadd(ground(F),DL);
const rawEq=bigadd(N,bigprod([sc(X,-1),[1]],bigprod(ground(sc(K,125)),[Z1])));
const badLive=resSylv(CL,remInX(liveEq,CL));
const badRaw=homAt(rawEq,num,den), tauR=homAt(ground(F),num,den);
if (typeof process!=="undefined" && process.argv.includes("--deficient-first-eight")) {
 const jp=ground(mul(X,xm)), yp=ground(xh), qp=ground(Q), lp=[sc(X,-1),[1]];
 const qden=bigprod([sc(Z1,5)],qp);
 const delta2=bigadd(bigprod([sc(Z1,2)],bigprod(jp,yp)),bigprod(lp,qp));
 const minus=a=>a.map(x=>sc(x,-1));
 const r0=bigadd(
   bigprod(bigprod(lp,ground(F)),[sc(U(Z1,Z1),5)]),
   bigprod(bigprod(jp,N),bigadd(delta2,minus(bigprod(lp,qden)))));
 const l0=bigadd(
   bigprod(bigprod(bigprod(lp,jp),bigprod(qp,qp)),N).map(x=>sc(x,5)),
   minus(bigprod(bigadd(bigprod(lp,qden),delta2),ground(F))));
 const test0=homAt(r0,num,den), test1=resSylv(CL,remInX(l0,CL));
 const qAt=homAt(bigprod(jp,qp),num,den);
 const newExpected={"7":[[95,65,84],[54,44,44],[89,12,94]],"21":[[84,28,103],[98,47,25],[64,98,70]],"57":[[9,36,92],[61,39,84],[33,0,3]],"93":[[46,97,41],[68,59,86],[24,68,85]],"107":[[49,56,57],[81,4,38],[84,43,65]]};
 const newChecks=[test0,test1,qAt];
 if(JSON.stringify(newChecks)!==JSON.stringify(newExpected[z])||!newChecks.every(r=>JSON.stringify(gcd(Qd,r))==="[1]")) throw Error("deficient marker brackets "+z);
}
out.push({z,Qd,re,rC,rLL,rMix,badLive,badRaw,tauR,
 guards:[res,gLead,gDen,lD,lCL,lQ,gHalf,lHR,gHRd,gLL,gMix,
 gcd(Qd,[1,mod(-z)]),gcd(Qd,badLive),gcd(Qd,badRaw),gcd(Qd,tauR)]});



 }
 return {p,Z,out};
}
const checked=testPrime(113);
const vectors=checked.out.map(a=>[a.z,a.Qd,a.re,a.rC,a.rLL,a.rMix,a.badLive,a.badRaw,a.tauR]);
const expect=[
 [7,[78,14,49,17],[105,64,54],[46,29,58],[19,53,71],[74,1,35],[61,4,8],[68,99,50],[28,108,31]],
 [21,[8,62,95,21],[1,48,65],[75,25,68],[81,13,25],[24,40,64],[107,51,29],[0,33,56],[14,96,66]],
 [57,[54,15,1,94],[15,101,67],[75,9,24],[76,50,20],[55,59,104],[29,86,42],[97,34,49],[41,89,83]],
 [93,[100,59,57,88],[48,83,19],[35,30,71],[53,44,80],[87,55,10],[60,108,24],[99,2,37],[38,54,70]],
 [107,[30,104,55,47],[71,18,53],[108,74,20],[65,36,7],[63,41,91],[35,99,104],[97,90,62],[57,29,26]]
];
if(JSON.stringify(vectors)!==JSON.stringify(expect)||
    !checked.out.every(a=>a.guards.length===15&&a.guards.every(g=>g.length===1&&g[0]===1)))
    throw Error(JSON.stringify(checked));
const receipt=[113,"five simple split roles","15 unit guards each",vectors];
if(typeof text==="function") text(receipt); else console.log(JSON.stringify(receipt));
