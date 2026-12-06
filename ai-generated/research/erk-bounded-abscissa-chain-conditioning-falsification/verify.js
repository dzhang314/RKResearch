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

const m=M,L=pow(m,2),tau=div(O,pow(m,3)),u=div(O,m),alpha=div(O,sub(O,mul(C(12),u)));
const A=[
 [Z,Z,Z,Z,Z],
 [C(1,2),Z,Z,Z,Z],
 [mul(C(6),u),sub(C(1,2),mul(C(6),u)),Z,Z,Z],
 [Z,sub(O,alpha),alpha,Z,Z],
 [sub(C(1,2),mul(C(2),L)),mul(C(2),L),Z,Z,Z]
];
const b=[C(1,6),sub(C(1,3),tau),C(1,3),C(1,6),tau];
const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),Z);
const Av=v=>A.map(row=>dot(row,v)),vA=v=>Array.from({length:5},(_,j)=>dot(v,A.map(r=>r[j])));
const one=Array(5).fill(O),c=Av(one),d=Av(c),cp=n=>c.map(x=>pow(x,n));
assert(c.every((x,i)=>eq(x,[Z,C(1,2),C(1,2),O,C(1,2)][i])),"clocks");
assert(d.every((x,i)=>eq(x,[Z,Z,sub(C(1,4),mul(C(3),u)),C(1,2),L][i])),"Ac");
assert(b.every(x=>signPoly(x.n)*signPoly(x.d)===1),"positive output");
const paths=A.flatMap((r,i)=>r.slice(0,i)).filter(x=>!eq(x,Z));
assert(paths.length===7&&A.every(r=>r.filter(x=>!eq(x,Z)).length<=2),"row cap");
const es=[one,c,cp(2),d,cp(3),c.map((x,i)=>mul(x,d[i])),Av(cp(2)),Av(d)], fs=[1,2,3,6,4,8,12,24];
es.forEach((v,i)=>assert(eq(mul(C(fs[i]),dot(b,v)),O),"tree "+i));
assert(Av(Av(d)).every(x=>eq(x,Z)),"A^4 zero on ones");
assert(eq(dot(b,Av(Av(d))),Z),"next chain");
const fact=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f},vs=[one],ls=[b];
for(let i=1;i<4;i++){vs.push(Av(vs[i-1]));ls.push(vA(ls[i-1]));}
const absA=A.map(row=>row.map(ar)),absb=b.map(ar),e2=sum(div(C(8),sub(m,C(12))),mul(C(8),u),neg(mul(C(2),tau))),e3=div(C(12),sub(m,C(12))),expected=[Z,e2,e3,Z];
let signed=[],absolute=[];
for(let n=1;n<=4;n++){
 let k=sum(...b.map((x,i)=>ar(mul(x,vs[n-1][i]))));
 for(let i=1;i<5;i++)for(let j=0;j<i;j++){
  let e=Z;
  for(let l=0;l<=n-2;l++)e=add(e,mul(ls[l][i],vs[n-2-l][j]));
  k=add(k,ar(mul(A[i][j],e)));
 }
 let v=one;for(let l=1;l<n;l++)v=absA.map(row=>dot(row,v));
 signed.push(sub(mul(C(fact(n)),k),C(n)));
 absolute.push(sub(mul(C(fact(n)),dot(absb,v)),O));
 assert(eq(signed[n-1],expected[n-1]),"signed chain "+n);
 assert(eq(absolute[n-1],expected[n-1]),"absolute chain "+n);
}
// The actual relative derivative in last row, coefficient a52.
const bushEntry=prod(C(8),b[4],A[4][1],add(d[4],mul(c[4],c[1])));
assert(eq(bushEntry,add(mul(C(16),m),mul(C(4),u))),"mixed-tree derivative");
// Explicit five separating tree-algebra indicators.
const cp0=c.map(x=>mul(sub(mul(C(2),x),O),sub(x,O)));
const cp1=c.map(x=>mul(x,sub(mul(C(2),x),O)));
const cph=c.map(x=>prod(C(4),x,sub(O,x)));
const dvals=[d[1],d[2],d[4]];
assert(dvals.every((x,i)=>dvals.every((y,j)=>i===j||!eq(x,y))),"distinct middle stage profiles");
function lagrange(x,i){return dvals.reduce((v,t,j)=>j===i?v:mul(v,div(sub(x,t),sub(dvals[i],t))),O)}
const inds=[cp0,...[0,1].map(j=>d.map((x,i)=>mul(cph[i],lagrange(x,j)))),cp1,d.map((x,i)=>mul(cph[i],lagrange(x,2)))];
for(let i=0;i<5;i++)for(let j=0;j<5;j++)assert(eq(inds[i][j],i===j?O:Z),"coordinate indicator");
// Compare each rooted-sum pairing against the nondegenerate diagonal b.
for(let i=0;i<5;i++)for(let j=0;j<5;j++)assert(eq(dot(b,inds[i].map((x,k)=>mul(x,inds[j][k]))),i===j?b[i]:Z),"tree pairing rank");
function evalF(a,x){function ev(p){let v=0n;for(let i=p.length-1;i>=0;i--)v=v*BigInt(x)+p[i];return v}let n=ev(a.n),d=ev(a.d),g=gcd(n,d);if(d<0n)g=-g;return (n/g)+"/"+(d/g);}
let lines=["PASS: all eight order-four tree equations, vanishing next chain, bounded clocks, positive b, at most two predecessor entries per row; exact signed and absolute chain formulas; exact mixed-tree derivative and five independent rooted-sum pairing rows."];
for(let x of [25,64,1024,1048576])lines.push("m="+x+": chain2 excess="+evalF(e2,x)+", chain3 excess="+evalF(e3,x)+", mixed-tree condition lower="+evalF(bushEntry,x)+".");
const receipt=lines.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
