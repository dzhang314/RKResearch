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
function shift24(a){
 let p=Array(a.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<=i;j++)p[j]+=a[i]*choose(i,j)*24n**BigInt(i-j);
 return trim(p);
}
function signPoly(a){
 let p=shift24(a),pos=p.every(x=>x>=0n),neg=p.every(x=>x<=0n);
 assert(pos||neg,"sign not established by positive shifted coefficients");
 return pos&&neg?0:pos?1:-1;
}
function ar(a){let s=signPoly(a.n)*signPoly(a.d);return s<0?neg(a):a}


const m=M,m2=pow(m,2),tau=div(O,pow(m,3)),u=div(O,m),alpha=div(O,sub(O,mul(C(12),u)));
const A=[[Z,Z,Z,Z,Z],[C(1,2),Z,Z,Z,Z],[mul(C(6),u),sub(C(1,2),mul(C(6),u)),Z,Z,Z],[Z,sub(O,alpha),alpha,Z,Z],[sub(C(1,2),mul(C(2),m2)),mul(C(2),m2),Z,Z,Z]];
const b=[C(1,6),sub(C(1,3),tau),C(1,3),C(1,6),tau],q=mul(b[4],A[4][0]),eta=mul(C(3),q);
const bd=[mul(C(9),q),div(mul(C(-2),q),b[1]),Z,eta,Z],ad=Array.from({length:5},()=>Array(5).fill(Z));
ad[4][0]=O;ad[3][1]=neg(eta);ad[3][2]=neg(eta);
const le=(a,b)=>signPoly(sub(b,a).n)*signPoly(sub(b,a).d)>=0;
for(let v of bd.concat(ad.flat()))assert(le(ar(v),O),"unit relative tangent");
const dot=(a,b)=>sum(...a.map((x,i)=>mul(x,b[i]))),av=(A,v)=>A.map(row=>dot(row,v)),had=(a,b)=>a.map((x,i)=>mul(x,b[i]));
function weights(A,b){
 const one=Array(5).fill(O),c=av(A,one),d=av(A,c),e=av(A,d),f=av(A,e);
 return [dot(b,one),dot(b,c),dot(b,d),dot(b,e),dot(b,f),dot(b,had(c,c)),dot(b,had(c,d))];
}
// Independently evaluate derivatives via dual arithmetic.
const D=(x,d=Z)=>({x,d}),DA=(a,b)=>D(add(a.x,b.x),add(a.d,b.d)),DM=(a,b)=>D(mul(a.x,b.x),add(mul(a.d,b.x),mul(a.x,b.d)));
const dd=(a,b)=>a.reduce((x,y,i)=>DA(x,DM(y,b[i])),D(Z)),dv=(A,v)=>A.map(row=>dd(row,v)),dh=(a,b)=>a.map((x,i)=>DM(x,b[i]));
const AA=A.map((row,i)=>row.map((x,j)=>D(x,mul(x,ad[i][j])))),bb=b.map((x,i)=>D(x,mul(x,bd[i]))),one=Array(5).fill(D(O));
const c=dv(AA,one),d=dv(AA,c),e=dv(AA,d),f=dv(AA,e),g=[one,c,d,e,f,dh(c,c),dh(c,d)].map(v=>dd(bb,v).d);
for(let i=0;i<6;i++)assert(eq(g[i],Z),"preserved tangent "+i);
const target=mul(C(8),g[6]),known=sum(mul(C(-16),m),mul(C(8),u),neg(pow(u,3)));
assert(eq(target,known),"mixed relative tangent");
const base=weights(A,b);
for(let sign of [-1,1]){
 const eps=div(C(sign,100),m2);
 const r=sub(O,div(sum(div(mul(q,eps),C(2)),prod(b[4],pow(A[4][0],2),pow(eps,2))),b[3]));
 const Ab=A.map(row=>row.slice());Ab[4][0]=mul(A[4][0],add(O,eps));Ab[3]=Ab[3].map(x=>mul(x,r));
 const B=b.slice();B[1]=sub(b[1],prod(C(2),q,eps));B[3]=div(b[3],r);B[0]=sub(sub(b[0],sub(B[1],b[1])),sub(B[3],b[3]));
 const wb=weights(Ab,B);
 for(let i=0;i<6;i++)assert(eq(wb[i],base[i]),"finite exact chain+lower preservation "+i);
 const expected=sub(mul(target,eps),prod(C(4),b[4],pow(A[4][0],2),pow(eps,2)));
 assert(eq(mul(C(8),sub(wb[6],base[6])),expected),"finite mixed formula");
 if(sign<0){
  const clocks=av(Ab,Array(5).fill(O));
  for(let x of clocks)assert(le(Z,x)&&le(x,O),"finite nonnegative bounded clocks");
  for(let x of B)assert(signPoly(x.n)*signPoly(x.d)===1,"positive output weights");
 }
}
const receipt="PASS: bounded five-stage family unit relative tangent, all chain and lower-order derivatives preserved, mixed derivative exactly -16m+8/m-m^-3; finite perturbation at ε=±1/(100m²) preserves all chain and lower-order weights identically in m; negative perturbation keeps clocks in [0,1] and positive output weights.";
if(typeof text==="function")text(receipt);else console.log(receipt);
