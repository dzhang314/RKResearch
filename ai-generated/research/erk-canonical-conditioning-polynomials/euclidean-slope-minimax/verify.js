#!/usr/bin/env node
"use strict";
// Exact BigInt rational-polynomial verification, no numerical SDP solver.
// Polynomial coefficients are ascending powers of x.
const assert = (p, msg="assertion failed") => { if (!p) throw Error(msg); };
const abs = n => n < 0n ? -n : n;
function gcd(a,b) { a=abs(a); b=abs(b); while(b) [a,b]=[b,a%b]; return a; }
function trim(a) { a=a.slice(); while(a.length>1 && a.at(-1)===0n) a.pop(); return a; }
const pzero = a => a.length===1 && a[0]===0n;
function padd(a,b) {
  return trim(Array.from({length:Math.max(a.length,b.length)}, (_,i)=>(a[i]||0n)+(b[i]||0n)));
}
const pneg = a => a.map(v=>-v);
function pmul(a,b) {
  const c=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++) c[i+j]+=a[i]*b[j];
  return trim(c);
}
const peq = (a,b) => pzero(padd(a,pneg(b)));
function norm(p,q) {
  p=trim(p); q=trim(q); assert(!pzero(q),"zero denominator");
  if(pzero(p)) return [[0n],[1n]];
  let g=0n; for(const a of [...p,...q]) g=gcd(g,a);
  if(q.at(-1)<0n) g=-g;
  return [p.map(v=>v/g),q.map(v=>v/g)];
}
const Q = (a,b=1) => norm([BigInt(a)],[BigInt(b)]);
const P = a => norm(a.map(BigInt),[1n]);
const zero=Q(0), one=Q(1), X=P([0,1]);
const add=(a,b)=>norm(padd(pmul(a[0],b[1]),pmul(b[0],a[1])),pmul(a[1],b[1]));
const neg=a=>[pneg(a[0]),a[1]];
const sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>norm(pmul(a[0],b[0]),pmul(a[1],b[1]));
const div=(a,b)=>norm(pmul(a[0],b[1]),pmul(a[1],b[0]));
const eq=(a,b)=>peq(pmul(a[0],b[1]),pmul(b[0],a[1]));
const iszero=a=>pzero(a[0]);
const sq=a=>mul(a,a);
const sum=a=>a.reduce(add,zero);
const dot=(a,b)=>sum(a.map((v,i)=>mul(v,b[i])));
function sgn(a) {
  assert(a[0].length===1 && a[1].length===1,"sgn needs a rational number");
  return a[0][0]<0n?-1:a[0][0]>0n?1:0;
}
const aq=a=>sgn(a)<0?neg(a):a;
const scale=(a,k)=>mul(a,Q(k));
function peval(a,x) { let y=zero; for(let i=a.length-1;i>=0;i--) y=add(Q(a[i]),mul(x,y)); return y; }
function det(M) {
  if(!M.length) return one;
  if(M.length===1) return M[0][0];
  // Small symbolic matrices only.
  return sum(M[0].map((a,j)=>scale(mul(a,det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))),j%2?-1:1)));
}
function detRat(M) {
  let N=M.map(r=>r.slice()), d=one;
  for(let i=0;i<N.length;i++) {
    let p=i; while(p<N.length && iszero(N[p][i])) p++;
    if(p===N.length) return zero;
    if(p!==i) { [N[p],N[i]]=[N[i],N[p]]; d=neg(d); }
    let a=N[i][i]; d=mul(d,a);
    for(let j=i+1;j<N.length;j++) {
      let r=div(N[j][i],a);
      for(let k=i+1;k<N.length;k++) N[j][k]=sub(N[j][k],mul(r,N[i][k]));
      N[j][i]=zero;
    }
  }
  return d;
}
function forward(B,x) {
  let k=[];
  for(let i=0;i<B.length;i++) k.push(add(one,mul(x,dot(B[i].slice(0,i),k))));
  return k;
}
function dual(A,b,x) {
  const n=b.length, s=b.map(sgn), ab=b.map(aq);
  const ds=A.map(r=>r.every(iszero)?1:sgn(dot(r,s.map(v=>Q(v)))));
  assert(ds.every(v=>v!==0),"nonzero signed row sums required");
  const B=A.map((r,i)=>r.map((v,j)=>scale(v,ds[i]*s[j])));
  const k=forward(B,x), v=k.map((a,i)=>scale(a,s[i]));
  const r=A.map((a,i)=>scale(dot(a,v),ds[i]));
  if(k.some(iszero)||r.some((a,i)=>!A[i].every(iszero)&&iszero(a))) return null;
  const J=dot(ab,k);
  const tau=A.map((a,i)=>a.every(iszero)?zero:div(mul(x,k[i]),r[i]));
  const mu=Array(n).fill(zero);
  for(let i=n-1;i>=0;i--) mu[i]=add(mul(J,ab[i]),mul(x,sum(
    Array.from({length:n-i-1},(_,l)=>mul(B[i+1+l][i],mu[i+1+l])))));
  const lam=mu.map((a,i)=>div(a,k[i]));
  const M=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>sub(
    sub(i===j?lam[i]:zero,mul(b[i],b[j])),
    sum(A.map((a,l)=>mul(mul(lam[l],tau[l]),mul(a[i],a[j])))))));
  assert(M.every(row=>iszero(dot(row,v))),"Mv must vanish");
  assert(eq(sum(mu),sq(J)),"dual objective must be J^2");
  assert(k.every((a,i)=>eq(a,add(one,mul(x,r[i])))),"rank-one constraints");
  return {B,k,v,r,J,tau,mu,lam,M};
}
function visible(A,b) {
  let V=b.map(x=>!iszero(x));
  for(let i=b.length-1;i>=0;i--) if(V[i]) for(let j=0;j<i;j++) if(!iszero(A[i][j])) V[j]=true;
  return V;
}
function consistent(A,b) {
  let V=visible(A,b), E=Array.from({length:b.length},()=>[]);
  function addPairs(w) {
    for(let j=0;j<w.length;j++) for(let k=j+1;k<w.length;k++) if(!iszero(w[j])&&!iszero(w[k])) {
      let l=sgn(w[j])*sgn(w[k]); E[j].push([k,l]); E[k].push([j,l]);
    }
  }
  A.forEach((r,i)=>{if(V[i]) addPairs(r);}); addPairs(b);
  let s=Array(b.length).fill(0);
  for(let i=0;i<b.length;i++) if(V[i]&&!s[i]) {
    s[i]=1; let stack=[i];
    while(stack.length) {
      let j=stack.pop();
      for(const [k,l] of E[j]) {
        let t=l*s[j]; if(s[k]&&s[k]!==t) return false;
        if(!s[k]) { s[k]=t; stack.push(k); }
      }
    }
  }
  return true;
}
function W(A,b,x) { return dot(b.map(aq),forward(A.map(r=>r.map(aq)),x)); }

// Signed three-stage exact example, including the feasible radical vector.
const A3=[[Q(0),Q(0),Q(0)],[Q(1),Q(0),Q(0)],[Q(1),Q(-1),Q(0)]];
const b3=[Q(1,3),Q(1,3),Q(1,3)];
assert(!consistent(A3,b3)); assert(eq(W(A3,b3,one),Q(7,3)));
const H=(a,b=zero)=>[a,b]; // a + b sqrt(5)
const hadd=(a,b)=>H(add(a[0],b[0]),add(a[1],b[1]));
const hmul=(a,b)=>H(add(mul(a[0],b[0]),scale(mul(a[1],b[1]),5)),
                       add(mul(a[0],b[1]),mul(a[1],b[0])));
const heq=(a,b)=>eq(a[0],b[0])&&eq(a[1],b[1]);
const e1=[H(one),H(zero)], e2=[H(zero),H(Q(2))],
      e3=[H(one,Q(1,5)),H(Q(2),Q(2,5))];
const hnorm2=v=>v.map(a=>hmul(a,a)).reduce(hadd,H(zero));
assert(heq(hnorm2(e3),H(Q(6),Q(2)))); // (1+sqrt(5))^2
const out=e1.map((a,i)=>hmul(H(Q(1,3)),hadd(hadd(a,e2[i]),e3[i])));
assert(heq(hnorm2(out),H(Q(21,9),Q(4,9)))); // ((1+2sqrt(5))/3)^2

// Exact 3/8 dual, symbolic in x.
const A=[[Q(0),Q(0),Q(0),Q(0)],[Q(1,3),Q(0),Q(0),Q(0)],
         [Q(-1,3),Q(1),Q(0),Q(0)],[Q(1),Q(-1),Q(1),Q(0)]];
const b=[Q(1,8),Q(3,8),Q(3,8),Q(1,8)];
const C=[[Q(0),Q(0),Q(0),Q(0)],[Q(1,2),Q(0),Q(0),Q(0)],
         [Q(0),Q(1,2),Q(0),Q(0)],[Q(0),Q(0),Q(1),Q(0)]];
const bc=[Q(1,6),Q(1,3),Q(1,3),Q(1,6)];
assert(!consistent(A,b)); assert(consistent(C,bc));
const {k,r,J,mu,lam,M}=dual(A,b,X);
const ks=[one,div(P([3,1]),Q(3)),div(P([3,2,1]),Q(3)),
          div(mul(P([1,1]),P([3,0,1])),Q(3))];
assert(k.every((v,i)=>eq(v,ks[i])));
const rs=[zero,Q(1,3),div(P([2,1]),Q(3)),div(P([3,1,1]),Q(3))];
assert(r.every((v,i)=>eq(v,rs[i])));
const Jp=P([24,12,4,1]); assert(eq(J,div(Jp,Q(24))));
assert(eq(dot(bc,forward(C,X)),J));
const ws=[div(mul(P([1,1]),P([3,0,1])),Q(24)),
          div(P([3,2,1]),Q(8)),div(P([3,1]),Q(8)),Q(1,8)];
assert(mu.every((v,i)=>eq(v,mul(J,ws[i]))));
const P1=P([126,-81,-102,-75,-51,-19,-5,-1]);
const P2=P([216,-306,-621,-516,-279,-78,-13,0,1]);
const P3=P([54,-99,-132,-63,-17,0,1]);
const den=mul(P([2,1]),P([3,1,1]));
const minors=[
  div(mul(P([3,1]),P1),mul(Q(576),den)),
  div(mul(Jp,P2),mul(Q(36864),den)),
  div(mul(mul(mul(P([1,1]),P([3,0,1])),sq(Jp)),P3),
      mul(mul(mul(Q(786432),den),P([3,1])),P([3,2,1])))
];
for(let n=1;n<=3;n++) assert(eq(det(M.slice(0,n).map(r=>r.slice(0,n))),minors[n-1]),"minor "+n);
const z=Q(1,3);
assert(eq(peval(P1[0],z),Q(184088,2187)));
assert(eq(peval(P2[0].slice(0,7),z),Q(16115,729)));
assert(eq(peval(P3[0].slice(0,5),z),Q(307,81)));
assert([Q(184088,2187),Q(16115,729),Q(307,81)].every(v=>sgn(v)>0));

// Independent exact rational dual certificates for signed random cases.
let state=314159265;
function randint(a,b) { state=(Math.imul(1664525,state)+1013904223)>>>0; return a+state%(b-a+1); }
let trials=0, maxHalvings=0;
for(let n=2;n<=6;n++) for(let trial=0;trial<12;trial++) {
  let AA,bb;
  for(;;) {
    AA=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>j<i?Q(randint(-3,3),randint(1,3)):zero));
    bb=Array.from({length:n},()=>Q(randint(0,1)?randint(1,4):-randint(1,4),randint(1,4)));
    if(AA.every(row=>row.every(iszero)||!iszero(dot(row,bb.map(v=>Q(sgn(v))))))) break;
  }
  let proved=false;
  for(let k0=1;k0<=50;k0++) {
    const xx=Q(1n,2n**BigInt(k0)),d=dual(AA,bb,xx);
    if(!d||!d.k.every(v=>sgn(v)>0)||!d.r.every(v=>sgn(v)>=0)||!d.lam.every(v=>sgn(v)>0)) continue;
    let pd=true; for(let j=1;j<n;j++) if(sgn(detRat(d.M.slice(0,j).map(row=>row.slice(0,j))))<=0) pd=false;
    if(pd) { proved=true; maxHalvings=Math.max(maxHalvings,k0); break; }
  }
  assert(proved,"failed to certify a small interval point");
  trials++;
}
console.log("PASS: exact signed 3-stage radical optimum and triangle-consistency controls.");
console.log("PASS: all 3 symbolic 3/8 dual minors and rational interval bounds at x<=1/3.");
console.log("PASS: "+trials+" independent signed rational dual certificates (largest halving exponent "+maxHalvings+").");
