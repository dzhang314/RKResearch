"use strict";
// Integer-polynomial rational functions in M, no numerical evaluation in identities.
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
function shift1(a){
 let p=Array(a.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<=i;j++)p[j]+=a[i]*choose(i,j);
 return trim(p);
}
function signPoly(a){
 let p=shift1(a),pos=p.every(x=>x>=0n),neg=p.every(x=>x<=0n);
 assert(pos||neg,"sign not established by positive shifted coefficients");
 return pos&&neg?0:pos?1:-1;
}
function ar(a){let s=signPoly(a.n)*signPoly(a.d);return s<0?neg(a):a}
const M2=pow(M,2),twoM=sub(mul(C(2),M),O),denM=sub(M2,O),P=sub(mul(C(2),M2),O);
const b=[sub(C(1,2),div(O,mul(C(12),M2))),
 neg(div(add(mul(C(2),M),O),prod(C(24),M2,sub(M,O)))),
 neg(div(twoM,prod(C(24),M2,add(M,O)))),
 div(P,mul(C(4),denM))];
const a21=M,a32=neg(div(M,twoM)),a31=neg(div(prod(C(2),M,sub(M,O)),twoM)),
 a43=neg(div(prod(twoM,denM),prod(C(6),M2,P))),
 a42=div(prod(sum(mul(C(2),M2),mul(C(2),M),O),sub(M,O)),prod(C(6),M2,P)),
 a41=sub(sub(O,a42),a43);
const A=[[Z,Z,Z,Z],[a21,Z,Z,Z],[a31,a32,Z,Z],[a41,a42,a43,Z]];
function Av(v){return A.map(row=>row.reduce((s,a,j)=>add(s,mul(a,v[j])),Z))}
function vA(v){return Array.from({length:4},(_,j)=>A.reduce((s,r,i)=>add(s,mul(v[i],r[j])),Z))}
const dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),Z);
const one=Array(4).fill(O),c=Av(one),Ac=Av(c),cp=n=>c.map(x=>pow(x,n));
assert(c.every((x,i)=>eq(x,[Z,M,neg(M),O][i])),"clocks");
assert([1,-1,-1,1].every((s,i)=>signPoly(b[i].n)*signPoly(b[i].d)===s),"output signs");
assert([a21,a31,a32,a41,a42,a43].every((a,i)=>signPoly(a.n)*signPoly(a.d)===[1,-1,-1,1,1,-1][i]),"stage signs");
const expr=[one,c,cp(2),Ac,cp(3),c.map((x,i)=>mul(x,Ac[i])),Av(cp(2)),Av(Ac)];
const fs=[1,2,3,6,4,8,12,24];
expr.forEach((v,i)=>assert(eq(mul(C(fs[i]),dot(b,v)),O),"tree "+i));
const ba=vA(b);
for(let i=0;i<4;i++)assert(eq(ba[i],mul(b[i],sub(O,c[i]))),"D1");
let v=one;for(let i=0;i<4;i++)v=Av(v);assert(eq(dot(b,v),Z),"next chain");
const fact=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f};
const vs=[one],ls=[b];for(let i=1;i<4;i++){vs.push(Av(vs[i-1]));ls.push(vA(ls[i-1]))}
let cond=[],absoluteChain=[];
const absb=b.map(ar),absA=A.map(r=>r.map(ar));
for(let n=1;n<=4;n++){
 let r=dot(b.map((x,i)=>ar(mul(x,vs[n-1][i]))),one);
 if(n>1)for(let i=0;i<4;i++)for(let j=0;j<i;j++){
  let d=Z;for(let l=0;l<=n-2;l++)d=add(d,mul(ls[l][i],vs[n-2-l][j]));
  r=add(r,ar(mul(A[i][j],d)));
 }
 cond.push(sub(mul(C(fact(n)),r),C(n)));
 let av=one;for(let l=0;l<n-1;l++)av=absA.map(row=>dot(row,av));
 absoluteChain.push(sub(mul(C(fact(n)),dot(absb,av)),O));
}
const e1=div(add(mul(C(2),M2),O),prod(C(6),M2,denM)),
 e2=add(div(add(mul(C(2),M),O),prod(C(3),M,sub(M,O))),div(twoM,mul(C(6),M2)));
assert(cond.every((x,i)=>eq(x,[e1,e2,Z,Z][i])),"chain condition formulas");
assert(absoluteChain.every((x,i)=>eq(x,[e1,add(div(add(mul(C(2),M),O),prod(C(6),M,sub(M,O))),div(twoM,mul(C(6),M2))),Z,Z][i])),"absolute chain excess");
let bush=Z;
for(let i=0;i<4;i++){
 bush=add(bush,ar(mul(b[i],pow(c[i],3))));
 for(let j=0;j<i;j++)bush=add(bush,ar(prod(C(3),b[i],pow(c[i],2),A[i][j])));
}
bush=mul(C(4),bush);
const expectedBush=sum(mul(C(8,3),M),C(8),div(C(4),sub(M,O)),div(twoM,M2));
assert(eq(bush,expectedBush),"bush derivative");
function evalF(a,M){
 function p(x){return x.reduceRight((s,c)=>s*BigInt(M)+c,0n)}
 let n=p(a.n),d=p(a.d),g=gcd(n,d);if(d<0n)g=-g;return (n/g)+"/"+(d/g)
}

function check3(){
 const bb=[sub(O,div(O,mul(C(3),M2))),div(add(mul(C(3),M),C(2)),mul(C(12),M2)),div(sub(C(2),mul(C(3),M)),mul(C(12),M2))];
 const den=sub(mul(C(3),M),C(2)),a32=neg(div(mul(C(2),M),den)),a31=neg(div(mul(M,sub(mul(C(3),M),C(4))),den));
 const AA=[[Z,Z,Z],[M,Z,Z],[a31,a32,Z]];
 const av=v=>AA.map(row=>dot(row,v)),va=v=>Array.from({length:3},(_,j)=>AA.reduce((x,row,i)=>add(x,mul(v[i],row[j])),Z));
 function s43(p){
   let d=p.length-1,v=Array(d+1).fill(0n);
   for(let i=0;i<=d;i++)for(let j=0;j<=i;j++)v[j]+=p[i]*choose(i,j)*4n**BigInt(i-j)*3n**BigInt(d-i+j);
   let pos=v.every(x=>x>=0n),nn=v.every(x=>x<=0n);assert(pos||nn,"p3 shifted sign");
   return pos&&nn?0:pos?1:-1;
 }
 function ar3(a){return s43(a.n)*s43(a.d)<0?neg(a):a}
 const oo=Array(3).fill(O),cc=av(oo),aac=av(cc);
 assert(cc.every((x,i)=>eq(x,[Z,M,neg(M)][i])),"p3 clocks");
 const weights=[dot(bb,oo),dot(bb,cc),dot(bb,cc.map(x=>pow(x,2))),dot(bb,aac)];
 weights.forEach((x,i)=>assert(eq(mul(C([1,2,3,6][i]),x),O),"p3 tree"));
 assert(eq(dot(bb,av(aac)),Z),"p3 next chain");
 const vv=[oo],ll=[bb];for(let i=1;i<3;i++){vv.push(av(vv[i-1]));ll.push(va(ll[i-1]));}
 const cond=[];
 for(let n=1;n<=3;n++){
   let r=dot(bb.map((x,i)=>ar3(mul(x,vv[n-1][i]))),oo);
   if(n>1)for(let i=0;i<3;i++)for(let j=0;j<i;j++){
     let d=Z;for(let l=0;l<=n-2;l++)d=add(d,mul(ll[l][i],vv[n-2-l][j]));
     r=add(r,ar3(mul(AA[i][j],d)));
   }
   cond.push(sub(mul(C(fact(n)),r),C(n)));
 }
 const eta=div(den,mul(C(6),M2));
 assert(cond.every((x,i)=>eq(x,[eta,Z,Z][i])),"p3 signed chain");
 let bs=Z;
 for(let i=0;i<3;i++){
   bs=add(bs,ar3(mul(bb[i],pow(cc[i],2))));
   for(let j=0;j<i;j++)bs=add(bs,ar3(prod(C(2),bb[i],cc[i],AA[i][j])));
 }
 bs=mul(C(3),bs);assert(eq(bs,mul(C(9,2),M)),"p3 bush");
 // Also confirm absolute chain excesses are eta,0,0.
 let absA=AA.map(row=>row.map(ar3)),absb=bb.map(ar3),v=oo;
 for(let n=1;n<=3;n++){let e=sub(mul(C(fact(n)),dot(absb,v)),O);assert(eq(e,n===1?eta:Z),"p3 abs chain");v=absA.map(row=>dot(row,v));}
 return {eta,bs,A:AA,b:bb};
}
const p3=check3();

function verifySimilarity(){
 function at2(a){
   function sg(p){let v=Array(p.length).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<=i;j++)v[j]+=p[i]*choose(i,j)*2n**BigInt(i-j);
     let pos=v.every(x=>x>=0n),neg=v.every(x=>x<=0n);assert(pos||neg,"M>=2 sign");return pos&&neg?0:pos?1:-1;}
   return sg(a.n)*sg(a.d);
 }
 function aa(a){return at2(a)<0?neg(a):a}
 function le(a,b){return at2(sub(b,a))>=0}
 const matrix=(X,Y)=>X.map(row=>Array.from({length:Y[0].length},(_,j)=>row.reduce((s,x,i)=>add(s,mul(x,Y[i][j])),Z)));
 function test(AA,bb,p){
   const n=p,ones=Array(n).fill(O),oldc=AA.map(row=>dot(row,ones)),R=div(bb[1],bb[2]);
   if(p===3){assert(le(aa(div(AA[2][1],AA[2][0])),O)&&le(aa(div(bb[1],bb[0])),O),"p3 relative ratios");}
   else{
     assert(le(aa(R),C(5))&&le(aa(div(AA[2][1],AA[2][0])),C(1,2)),"p4 ratio guards");
     assert(le(aa(div(AA[3][1],AA[3][0])),C(1,4))&&le(aa(div(AA[3][2],AA[3][0])),C(1,4)),"p4 final row ratio guards");
   }
   for(let eps of [C(1,100),C(-1,100)]){
     let scales=Array(n).fill(Z);scales[1]=eps;if(p===4)scales[2]=neg(mul(R,eps));
     let T=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?add(O,scales[i]):j===0?neg(scales[i]):Z));
     let I=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?div(O,add(O,scales[i])):j===0?div(scales[i],add(O,scales[i])):Z));
     const B=matrix(matrix(T,AA),I),bp=matrix([bb],I)[0],cp=B.map(row=>dot(row,ones));
     let a=ones,b=ones;
     for(let j=1;j<=p+1;j++){
       assert(eq(dot(bb,a),dot(bp,b)),"similarity chain "+j);a=AA.map(row=>dot(row,a));b=B.map(row=>dot(row,b));
     }
     if(p===4)assert(eq(dot(bb,oldc.map(x=>pow(x,2))),dot(bp,cp.map(x=>pow(x,2)))),"preserve lower bush");
     let dw=sub(dot(bp,cp.map(x=>pow(x,p-1))),dot(bb,oldc.map(x=>pow(x,p-1))));
     let rhs=mul(bb[1],mul(pow(M,p-1),sub(pow(add(O,eps),p-2),O)));
     if(p===4)rhs=sub(rhs,mul(bb[2],mul(pow(M,p-1),sub(pow(add(O,scales[2]),p-2),O))));
     assert(eq(dw,rhs),"nonlinear similarity change");
   }
 }
 test(p3.A,p3.b,3);test(A,b,4);
}
verifySimilarity();
const receipts=["PASS: exact 4-stage order-four rational identities, D1, next chain zero, all signs M>1, signed and absolute chain formulas and nonlinear bush derivative."];
for(let m of [2,16,256,1048576])receipts.push("M="+m+": eta="+evalF(e2,m)+", bush condition="+evalF(bush,m)+".");
receipts.push("PASS: minimal 3-stage exact order3 identities and M>4/3 signs; signed/absolute chains and bush derivative.");
for(let m of [2,16,256,1048576])receipts.push("p3 M="+m+": eta="+evalF(p3.eta,m)+", bush condition="+evalF(p3.bs,m)+".");
receipts.push("PASS: exact similarity perturbation chain invariance for both families at ε=±1/100, p4 lower bush preserved, nonlinear bush change and M≥2 relative ratio guards.");
const receipt=receipts.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
