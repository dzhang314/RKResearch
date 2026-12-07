"use strict";
// Integer-polynomial rational functions in m, no numerical evaluation in identities.
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function trim(a){while(a.length>1&&!a.at(-1))a.pop();return a}
const pa=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const pn=a=>a.map(x=>-x);
function pm(a,b){let p=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>p[i+j]+=x*y));return trim(p)}
function pp(a,n){let p=[1n];while(n--)p=pm(p,a);return p}
function RF(n,d=[1n]){
 n=trim(n.slice());d=trim(d.slice());if(d.length===1&&!d[0])throw Error("zero denominator");
 if(n.length===1&&!n[0])return {n:[0n],d:[1n]};
 let g=0n;for(let x of [...n,...d])g=gcd(g,x);if(d.at(-1)<0n)g=-g;
 return {n:n.map(x=>x/g),d:d.map(x=>x/g)};
}
const C=(a,b=1)=>RF([BigInt(a)],[BigInt(b)]),Z=C(0),O=C(1),M=RF([0n,1n]);
const add=(a,b)=>RF(pa(pm(a.n,b.d),pm(b.n,a.d)),pm(a.d,b.d)),neg=a=>RF(pn(a.n),a.d),sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>RF(pm(a.n,b.n),pm(a.d,b.d)),div=(a,b)=>RF(pm(a.n,b.d),pm(a.d,b.n));
function pow(a,n){let r=O;while(n--)r=mul(r,a);return r}
const eq=(a,b)=>sub(a,b).n.every(x=>x===0n),assert=(x,m)=>{if(!x)throw Error(m)};
const sum=(...a)=>a.reduce(add,Z),prod=(...a)=>a.reduce(mul,O);
function choose(n,k){let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}

const absF=x=>x.n.at(-1)<0n?neg(x):x; // exact for constants; eventual sign for symbolic m
const le=(x,y)=>sub(y,x).n.at(-1)>=0n, dot=(a,b)=>sum(...a.map((x,i)=>mul(x,b[i])));
const av=(A,v)=>A.map(row=>dot(row,v)), va=(v,A)=>A.map((_,j)=>dot(v,A.map(r=>r[j])));
const zeros=n=>Array.from({length:n},()=>Array(n).fill(Z));
function mixed(A,b,a,r){
 const n=b.length,c=A.map(row=>sum(...row)),L=A.map(row=>sum(...row.map(absF))),Q=dot(b.map(absF),L),B=c.reduce((m,x)=>le(m,absF(x))?absF(x):m,Z);
 const cr=c.map(x=>pow(x,r)),ca=c.map(x=>pow(x,a)),d=av(A,cr),back=va(b.map((x,i)=>mul(x,ca[i])),A);
 const h=c.map((x,i)=>add(prod(C(a),b[i],pow(x,a-1),d[i]),prod(C(r),pow(x,r-1),back[i])));
 const S=dot(L,h.map(absF)),Od=b.map((x,i)=>prod(x,ca[i],d[i])),Ad=zeros(n);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)Ad[i][j]=mul(A[i][j],add(h[i],prod(b[i],ca[i],cr[j])));
 const k=sum(...Od.map(absF),...Ad.flat().map(absF)),k2=mul(C(2),add(Q,sum(...b.map((x,i)=>absF(mul(x,c[i]))))));
 return {c,L,Q,B,S,k,k2,h,Od,Ad,d,back}
}
// Independent dual-number evaluation of actual elementary weight.
const D=(x,d=Z)=>({x,d}),DA=(a,b)=>D(add(a.x,b.x),add(a.d,b.d)),DM=(a,b)=>D(mul(a.x,b.x),add(mul(a.d,b.x),mul(a.x,b.d)));
function DP(x,n){let r=D(O);while(n--)r=DM(r,x);return r}
function dual(A,b,a,r,where){
 const n=b.length,AA=A.map((row,i)=>row.map((x,j)=>D(x,where[0]===0&&where[1]===i&&where[2]===j?x:Z))),bb=b.map((x,i)=>D(x,where[0]===1&&where[1]===i?x:Z));
 const c=AA.map(row=>row.reduce(DA,D(Z))),cr=c.map(x=>DP(x,r)),ca=c.map(x=>DP(x,a)),d=AA.map(row=>row.reduce((s,x,i)=>DA(s,DM(x,cr[i])),D(Z)));
 return bb.reduce((s,x,i)=>DA(s,DM(x,DM(ca[i],d[i]))),D(Z)).d;
}
function chains(A,b){
 const n=b.length,c=A.map(row=>sum(...row)),d=av(A,c),ba=va(b,A),L=A.map(rr=>sum(...rr.map(absF)));
 const k1=sum(...b.map(absF)),Q=dot(b.map(absF),L);
 const k2=mul(C(2),add(Q,sum(...b.map((x,i)=>absF(mul(x,c[i]))))));
 let z=sum(...b.map((x,i)=>absF(mul(x,d[i]))));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)z=add(z,absF(mul(A[i][j],add(mul(b[i],c[j]),ba[i]))));
 return {k1,k2,k3:mul(C(6),z),ba,L,Q,c};
}
function otherBranchChecks(A,b){
 const {k1,k2,k3,ba,L,Q,c}=chains(A,b),B=c.reduce((m,x)=>le(m,absF(x))?absF(x):m,Z),n=b.length;
 const T=dot(L,ba.map(absF));assert(le(T,add(div(k3,C(6)),mul(B,Q))),"backward row bound");
 for(let p of [2,3]){
  let k=Z;
  for(let i=0;i<n;i++)k=add(k,absF(mul(b[i],pow(c[i],p))));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)k=add(k,absF(prod(C(p),A[i][j],b[i],pow(c[i],p-1))));
  assert(le(k,add(mul(pow(B,p),k1),prod(C(p),pow(B,p-1),Q))),"bush bound");
 }
 const cs=c.map(x=>pow(x,2)),d=av(A,cs);
 let k=sum(...b.map((x,i)=>absF(mul(x,d[i]))));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)k=add(k,absF(mul(A[i][j],add(mul(b[i],cs[j]),prod(C(2),c[i],ba[i])))));
 assert(le(k,add(prod(C(2),pow(B,2),k2),div(mul(B,k3),C(3)))),"extended bush bound");
}
function clone(A,b,k){
 const n=b.length,AA=zeros(n+1),bb=Array(n+1).fill(Z),g=Array.from({length:n+1},(_,i)=>i<=k?i:i===k+1?k:i-1);
 for(let i=0;i<n+1;i++)for(let j=0;j<i;j++){
  const I=g[i],J=g[j];if(I<=J)continue;
  if(J===k){let sh=C(i+1,7);AA[i][j]=j===k?add(A[I][J],sh):neg(sh);}
  else AA[i][j]=A[I][J];
 }
 for(let i=0;i<n+1;i++)bb[i]=i===k?add(b[k],C(2,5)):i===k+1?C(-2,5):b[g[i]];
 return [AA,bb];
}
function dead(A,b){
 const n=b.length,AA=A.map(row=>row.concat(Z));AA.push(Array.from({length:n+1},(_,i)=>i===n?Z:C(2*i+1,9)));
 return [AA,b.concat(Z)];
}
let checks=0,quotients=0,tables=0;
for(let n=2;n<=6;n++)for(let seed=1;seed<=7;seed++){
 const A=zeros(n),b=Array.from({length:n},(_,i)=>C(((seed*7+i*11)%17)-8,(i+1)%4+1));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)A[i][j]=C(((seed*13+i*7+j*11)%19)-9,(i+j)%4+1);
 otherBranchChecks(A,b);tables++;
 const [AA,bb]=clone(A,b,seed%n),[AD,bD]=dead(A,b);
 for(let a=1;a<=3;a++)for(let r=1;r<=4;r++){
  const t=mixed(A,b,a,r);
  assert(le(absF(sub(t.k,t.S)),mul(pow(t.B,a+r),t.k2)),"mixed triangle bound");
  for(let i=0;i<n;i++){
   assert(eq(dual(A,b,a,r,[1,i]),t.Od[i]),"dual output");checks++;
   for(let j=0;j<i;j++){assert(eq(dual(A,b,a,r,[0,i,j]),t.Ad[i][j]),"dual stage");checks++;}
  }
  assert(le(t.S,mixed(AA,bb,a,r).S),"quotient monotonic");
  assert(eq(t.S,mixed(AD,bD,a,r).S),"dead stage");quotients+=2;
 }
}
function frac(x){assert(x.n.length===1&&x.d.length===1,"constant");return x.n[0]+"/"+x.d[0];}
const rk4=[[Z,Z,Z,Z],[C(1,2),Z,Z,Z],[Z,C(1,2),Z,Z],[Z,Z,O,Z]];
const b4=[C(1,6),C(1,3),C(1,3),C(1,6)];
const r38=[[Z,Z,Z,Z],[C(1,3),Z,Z,Z],[C(-1,3),O,Z,Z],[O,C(-1),O,Z]];
const b38=[C(1,8),C(3,8),C(3,8),C(1,8)];
const s4=mixed(rk4,b4,1,1),s38=mixed(r38,b38,1,1);
assert(eq(s4.S,C(1,4))&&eq(mul(C(8),s4.k),C(4)),"classical");
assert(eq(s38.S,C(1,2)),"three eighths");
const m=M,U=div(O,m),alpha=div(O,sub(O,mul(C(12),U))),tau=div(O,pow(m,3)),L=pow(m,2);
const A5=[[Z,Z,Z,Z,Z],[C(1,2),Z,Z,Z,Z],[mul(C(6),U),sub(C(1,2),mul(C(6),U)),Z,Z,Z],[Z,sub(O,alpha),alpha,Z,Z],[sub(C(1,2),mul(C(2),L)),mul(C(2),L),Z,Z,Z]];
const b5=[C(1,6),sub(C(1,3),tau),C(1,3),C(1,6),tau],s5=mixed(A5,b5,1,1);
function lim1(x){
 const d=x.n.length-x.d.length;if(d<1)return Z;if(d>1)throw Error("higher growth");
 return C(x.n.at(-1),x.d.at(-1));
}
assert(eq(lim1(s5.S),C(4))&&eq(lim1(mul(C(8),s5.k)),C(32)),"bounded-clock leading constants");
const receipt=[
 "PASS: "+tables+" exact rational tableaus; "+checks+" independent relative dual derivative identities; all mixed/other-branch bounds; "+quotients+" clone and dead-stage comparisons.",
 "Classical RK4: S="+frac(s4.S)+", mixed-tree κ="+frac(mul(C(8),s4.k))+".",
 "3/8 rule: S="+frac(s38.S)+", mixed-tree κ="+frac(mul(C(8),s38.k))+".",
 "Five-stage bounded-clock counterexample: exact rational-function leading limits S/m=4, mixed-tree κ/m=32."
].join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
