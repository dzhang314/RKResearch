"use strict";
const z=[0n,1n],o=[1n,1n],abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],aq=a=>[abs(a[0]),a[1]],assert=(s,m)=>{if(!s)throw Error(m)};
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),fmt=a=>a[0]+"/"+a[1],pow=(a,k)=>{let x=o;while(k--)x=mul(x,a);return x};


function fact(n){let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f;}
function trees(p){
 let t=[{n:1,m:0,cs:[],fac:1n,sigma:1n,key:"()"}];
 for(let n=2;n<=p;n++){
  let upto=t.length,cs=[];
  for(let m=0;m<n;m++){
   function visit(rem,i){
    if(!rem){let fac=BigInt(n),sigma=fact(m),cnt={};
     for(let j of cs){fac*=t[j].fac;sigma*=t[j].sigma;cnt[j]=(cnt[j]||0)+1;}
     for(let k of Object.values(cnt))sigma*=fact(k);
     t.push({n,m,cs:cs.slice(),fac,sigma,key:"("+"T".repeat(m)+cs.map(j=>t[j].key).join("")+")"});return;}
    for(let j=i;j<upto&&t[j].n<=rem;j++){cs.push(j);visit(rem-t[j].n,j);cs.pop();}
   }visit(n-1-m,0);
  }
 }return t;
}
function library(p){
 const t=trees(p),N=t.length,ids=new Map(t.map((u,i)=>[u.key,i])),A=Array.from({length:N},()=>Array(N).fill(0n)),c=t.map(u=>BigInt(u.m));
 for(let i=0;i<N;i++)for(let j of t[i].cs)A[i][j]++;
 const phi=[];
 for(let v of t){
  let y=c.map(x=>x**BigInt(v.m));
  for(let u of v.cs)y=y.map((x,i)=>x*t[i].cs.reduce((s,j)=>s+phi[u][j],0n));
  phi.push(y);
 }
 const H=Array.from({length:N},(_,i)=>phi.map(v=>v[i])),U=Array.from({length:N},()=>Array(N).fill(0n)),occ=[],shift=[];
 const type=(m,cs)=>{cs.sort((a,b)=>a-b);let j=ids.get("("+"T".repeat(m)+cs.map(k=>t[k].key).join("")+")");assert(j!==undefined,"colored type");return j;};
 for(let i=0;i<N;i++){
  let edge=0,colors=[];
  function expand(k){
   let children=[];
   for(let m=0;m<t[k].m;m++){colors[edge]=1;children.push({edge:edge++,time:true});}
   for(let j of t[k].cs){colors[edge]=0;let e=edge++;children.push({edge:e,time:false,node:expand(j)});}
   return {type:k,children};
  }
  const root=expand(i);assert(edge===t[i].n-1,"edge occurrences");occ.push(root);
  function prune(v,mask){
   let m=0,cs=[];
   for(let ch of v.children)if(mask&(1<<ch.edge)){if(ch.time)m++;else cs.push(prune(ch.node,mask));}
   return type(m,cs);
  }
  // In the source transform, selected state edges contract and selected time edges delete.
  function contract(v,mask){
   let m=0,cs=[];
   for(let ch of v.children){
    const selected=Boolean(mask&(1<<ch.edge));
    if(ch.time){if(!selected)m++;continue;}
    const w=contract(ch.node,mask);
    if(selected){m+=w.m;cs.push(...w.cs);}
    else cs.push(type(w.m,w.cs));
   }
   return {m,cs};
  }
  let col=new Map();
  for(let F=0;F<(1<<edge);F++){
   let g=0,e=0;for(let j=0;j<edge;j++)if(F&(1<<j)){if(colors[j])e++;else g++;}
   U[i][prune(root,F)]+=((edge-g-e)%2?-1n:1n);
   const w=contract(root,F),j=type(w.m,w.cs);
   assert(t[j].n===t[i].n-g-e,"colored contraction size");
   const key=j+":"+g+":"+e;col.set(key,(col.get(key)||0n)+1n);
  }
  assert(U[i][i]===1n&&U[i].slice(i+1).every(x=>!x),"unit triangular row transform");
  shift.push([...col].map(([key,w])=>{let [j,g,e]=key.split(":").map(Number);return {j,g,e,w};}));
 }
 const D=U.map(row=>Array.from({length:N},(_,j)=>row.reduce((s,a,i)=>s+a*H[i][j],0n)));
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
  if(t[j].n<t[i].n||t[j].n===t[i].n&&i!==j)assert(D[i][j]===0n,"colored surjection triangle");
  if(i===j)assert(D[i][i]===t[i].sigma,"colored automorphism diagonal");
 }
 return {t,A,c,H,U,D,occ,shift};
}
function checkHom(lib){
 const {t,D,H,occ}=lib;
 function combine(a,b){let res=new Map();for(let [i,m]of a)for(let [j,n]of b)res.set(i|j,(res.get(i|j)||0n)+m*n);return res;}
 function maps(k,v){
  let out=new Map([[0,1n]]);
  for(let m=0;m<t[k].m;m++){
   let choices=new Map(v.children.filter(ch=>ch.time).map(ch=>[1<<ch.edge,1n]));out=combine(out,choices);
  }
  for(let j of t[k].cs){
   let choices=new Map();
   for(let ch of v.children)if(!ch.time)for(let [mask,w]of maps(j,ch.node)){
    let M=mask|(1<<ch.edge);choices.set(M,(choices.get(M)||0n)+w);
   }
   out=combine(out,choices);
  }return out;
 }
 for(let i=0;i<t.length;i++)for(let j=0;j<t.length;j++){
  const x=maps(j,occ[i]),full=(1<<(t[i].n-1))-1;
  assert([...x.values()].reduce((s,w)=>s+w,0n)===H[i][j],"colored hom count");
  assert((x.get(full)||0n)===D[i][j],"colored image-surjection count");
 }
 return t.length**2;
}
// Sparse bivariate polynomials encoded by 16*g+e (degree <= 5 in this replay).
const pol=(c=0n)=>new Map(c?[[0,c]]:[]);
function pa(a,b){let c=new Map(a);for(let [k,v]of b){let x=(c.get(k)||0n)+v;if(x)c.set(k,x);else c.delete(k);}return c;}
function pm(a,b){let c=new Map();for(let [i,x]of a)for(let [j,y]of b)c.set(i+j,(c.get(i+j)||0n)+x*y);return c;}
function pp(a,n){let r=pol(1n);while(n--)r=pm(r,a);return r;}
function checkShift(lib){
 const {t,shift,H,c}=lib,N=t.length,phi=[];
 for(let v of t){
  let y=c.map(x=>pp(new Map([[0,x],[1,1n]]),v.m));
  for(let u of v.cs)y=y.map((x,i)=>{
   let a=pol();for(let j of t[i].cs)a=pa(a,phi[u][j]);
   const b=new Map([...phi[u][i]].map(([k,v])=>[k+16,v]));
   return pm(x,pa(a,b));
  });
  phi.push(y);
 }
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
  let want=pol();
  for(let q of shift[j]){const k=16*q.g+q.e;want.set(k,(want.get(k)||0n)+q.w*H[i][q.j]);}
  const got=phi[j][i],keys=new Set([...want.keys(),...got.keys()]);
  assert([...keys].every(k=>(want.get(k)||0n)===(got.get(k)||0n)),"bivariate shift");
 }
 return N*N;
}
function unshift(lib,e,gamma,eta){
 let y=[];
 for(let j=0;j<lib.t.length;j++)y.push(sub(e[j],sum(lib.shift[j].filter(q=>q.g+q.e>0).map(q=>mul(mul(Q(q.w),mul(pow(gamma,q.g),pow(eta,q.e))),y[q.j])))));
 return y;
}
function solve(lib,e,rho,gamma,eta){
 const {t,D,U,H}=lib,N=t.length,x=unshift(lib,e,gamma,eta).map((v,i)=>div(v,pow(rho,t[i].n-1))),y=[];
 for(let j=0;j<N;j++)y.push(div(sub(x[j],sum(y.map((v,i)=>mul(v,Q(D[i][j]))))),Q(t[j].sigma)));
 return Array.from({length:N},(_,j)=>sum(y.map((v,i)=>mul(v,Q(U[i][j])))));
}
const dotSparse=(a,b)=>sum(a.flatMap((x,i)=>x[0]&&b[i][0]?[mul(x,b[i])]:[]));
function weights(A,b,c,t){
 const phi=[],s=b.length;
 for(let v of t){
  let y=c.map(x=>pow(x,v.m));
  for(let u of v.cs)y=y.map((x,i)=>mul(x,dotSparse(A[i],phi[u])));
  phi.push(y);
 }
 return phi.map(v=>dotSparse(b,v));
}
function mod(a,N){a%=N;return a<0n?a+N:a;}
function invmod(a,N){let u=1n,v=0n,b=N;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}assert(a===1n,"unit mod N");return mod(u,N);}
function checkMod(lib,nn){
 const {t,D,U,H}=lib,N=BigInt(nn),n=t.length,e=t.map((_,i)=>mod(BigInt(i*i+3*i+7),N)),y=[];
 for(let j=0;j<n;j++){
  let v=e[j];for(let i=0;i<j;i++)v=mod(v-y[i]*D[i][j],N);
  y.push(mod(v*invmod(mod(t[j].sigma,N),N),N));
 }
 const w=Array.from({length:n},(_,j)=>mod(y.reduce((v,x,i)=>v+x*U[i][j],0n),N));
 for(let j=0;j<n;j++)assert(mod(w.reduce((v,x,i)=>v+x*H[i][j],0n),N)===e[j],"composite ring colored profile");
 return n;
}
function mesh(x,B,k){
 let d=BigInt(B)**BigInt(k),n=x[0]*d,den=x[1],i=n/den,r=n%den;
 if(2n*abs(r)>den||(2n*abs(r)===den&&abs(i)%2n))i+=n<0n?-1n:1n;
 return Q(i,d);
}
function inRadix(x,B){let d=x[1],g;while((g=gcd(d,BigInt(B)))>1n)d/=g;return d===1n;}
function repair(lib,A,b,c,rho){
 const s=b.length,N=lib.t.length,total=s+N-1,old=weights(A,b,c,lib.t),gamma=A[0][0],eta=c[0];
 const w=solve(lib,lib.t.map((v,j)=>sub(Q(1,v.fac),old[j])),rho,gamma,eta);
 const AA=A.map(row=>row.concat(Array(N-1).fill(z))),bb=b.slice(),cc=c.slice();bb[0]=add(bb[0],w[0]);
 for(let i=1;i<N;i++){
  const row=Array(total).fill(z);row[s+i-1]=gamma;
  for(let j=0;j<i;j++)if(lib.A[i][j])row[j===0?0:s+j-1]=mul(rho,Q(lib.A[i][j]));
  AA.push(row);bb.push(w[i]);cc.push(add(eta,mul(rho,Q(lib.c[i]))));
 }
 return [AA,bb,cc,w];
}
const lines=[],libs=[];
let homChecks=0,shiftChecks=0;
for(let p=1;p<=6;p++){
 const lib=library(p);libs[p]=lib;
 let h=p<=5?checkHom(lib):0,sh=checkShift(lib);homChecks+=h;shiftChecks+=sh;
 lines.push("p="+p+": "+lib.t.length+" colored stages, exact unit row transform and diagonal; "+h+" independent hom/image-mask pairs, "+sh+" bivariate shift identities.");
}
let ringChecks=0;for(let [p,N]of [[3,9],[5,25],[6,121]])ringChecks+=checkMod(libs[p],N);
const method=(name,p,B,A,b,c,common=false)=>({name,p,B,A:A.map(row=>row.map(x=>Array.isArray(x)?Q(...x):Q(x))),b:b.map(x=>Array.isArray(x)?Q(...x):Q(x)),c:c.map(x=>Array.isArray(x)?Q(...x):Q(x)),common});
const examples=[
 method("independent 3-stage order3",3,6,[[0,0,0],[[1,3],0,0],[-1,2,0]],[0,[3,4],[1,4]],[[1,5],[1,3],1]),
 method("classical RK4",4,6,[[0,0,0,0],[[1,2],0,0,0],[0,[1,2],0,0],[0,0,1,0]],[[1,6],[1,3],[1,3],[1,6]],[0,[1,2],[1,2],1]),
 method("common-diagonal order2",2,2,[[[1,3],0],[1,[1,3]]],[[5,6],[1,6]],[[1,3],[4,3]],true)
];
{
 const p=3,lib=libs[p],gamma=Q(1,5),eta=Q(2,7),rho=Q(1,3);
 const A=lib.A.map((r,i)=>r.map((x,j)=>i===j?gamma:mul(rho,Q(x)))),c=lib.c.map(x=>add(eta,mul(rho,Q(x))));
 const b=solve(lib,lib.t.map(t=>Q(1,t.fac)),rho,gamma,eta);
 examples.push({name:"shifted colored common-diagonal order3",p,B:6,A,b,c,common:true});
}
let paid=0,repairs=0;
for(let m of examples){
 const {p,B,A,b,c,common}=m,t=libs[p].t;
 assert(weights(A,b,c,t).every((x,i)=>eq(mul(Q(t[i].fac),x),o)),"original colored order");
 for(let r of [1,2]){
  const rho=Q(1,BigInt(B)**BigInt(r)),k=(p+1)*r+4,AA=A.map(row=>row.map(x=>mesh(x,B,k))),bb=b.map(x=>mesh(x,B,k)),cc=c.map(x=>mesh(x,B,k));
  const delta=Q(1,BigInt(B)**BigInt(k));cc[1]=add(cc[1],delta);bb[bb.length-1]=add(bb.at(-1),delta);
  const [P,w,d,cor]=repair(libs[p],AA,bb,cc,rho);
  assert(cor.some(x=>x[0]),"nontrivial correction");
  assert(weights(P,w,d,t).every((x,i)=>eq(mul(Q(t[i].fac),x),o)),"repaired colored order");
  assert(P.flat().concat(w,d).every(x=>inRadix(x,B)),"radix guard");
  assert(P.length===b.length+t.length-1&&eq(P[0][0],AA[0][0])&&eq(d[0],cc[0]),"merged pure first");
  if(common)assert(P.every((row,i)=>eq(row[i],AA[0][0])),"common diagonal");
  paid+=t.length;repairs++;
 }
 lines.push(m.name+": two nontrivial exact colored repairs, reused first stage with its independent clock.");
}

// A smaller adaptive one-stage repair when only the three order-two weights are paid.
let adaptive=0;
for(let m of examples){
 const {B,A,b,c,common}=m;
 for(let r of [1,2]){
  const rho=Q(1,BigInt(B)**BigInt(r)),k=3*r+4,AA=A.map(row=>row.map(x=>mesh(x,B,k))),bb=b.map(x=>mesh(x,B,k)),cc=c.map(x=>mesh(x,B,k));
  const delta=Q(1,BigInt(B)**BigInt(k));cc[1]=add(cc[1],delta);bb[bb.length-1]=add(bb.at(-1),delta);
  const gamma=AA[0][0],eta=cc[0],d=AA.map(sum),e0=sub(o,sum(bb)),ed=sub(Q(1,2),dotSparse(bb,d)),ec=sub(Q(1,2),dotSparse(bb,cc));
  const a=div(sub(ed,mul(e0,gamma)),rho),ct=add(eta,div(sub(ec,mul(e0,eta)),rho)),s=bb.length;
  const P=AA.map(row=>row.concat([z]));P.push(Array.from({length:s+1},(_,j)=>j===0?a:j===s?gamma:z));
  const w=bb.slice();w[0]=add(w[0],sub(e0,rho));w.push(rho);const c1=cc.concat([ct]);
  assert(weights(P,w,c1,libs[2].t).every((x,i)=>eq(mul(Q(libs[2].t[i].fac),x),o)),"adaptive colored order2");
  assert(P.flat().concat(w,c1).every(x=>inRadix(x,B)),"adaptive radix guard");
  if(common)assert(P.every((row,i)=>eq(row[i],gamma)),"adaptive common diagonal");
  adaptive+=3;
 }
}
lines.push("PASS: "+adaptive+" additional paid colored identities in adaptive one-extra-stage order-two repairs.");

// Explicit raw freedom at the first inadmissible grade.
let inadmissible=0;
for(let [B,q]of [[2,3],[6,5]]){
 const lib=libs[q],rho=Q(1,B),A=lib.A.map(row=>row.map(x=>mul(rho,Q(x)))),c=lib.c.map(x=>mul(rho,Q(x)));
 for(let k of [3,6]){
  const e=lib.t.map(t=>t.n<q?Q(1,t.fac):mesh(Q(1,t.fac),B,k)),w=solve(lib,e,rho,z,z),read=weights(A,w,c,lib.t);
  assert(read.every((x,i)=>eq(x,e[i]))&&w.every(x=>inRadix(x,B)),"first inadmissible raw freedom");
  for(let i=0;i<lib.t.length;i++)if(lib.t[i].n===q){assert(!eq(mul(Q(lib.t[i].fac),read[i]),o),"each inadmissible target fails");inadmissible++;}
 }
}
lines.push("PASS: "+inadmissible+" independently prescribed raw first-inadmissible-grade targets, all lower paid weights exact.");
const receipt=["PASS: "+homChecks+" independent colored hom/image-mask pairs, "+shiftChecks+" bivariate shift polynomial identities, "+ringChecks+" composite-ring raw profile coordinates; "+repairs+" finite-radix repairs, "+paid+" paid colored order identities.",...lines].join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
