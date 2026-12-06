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


const absF=x=>x.n.at(-1)<0n?neg(x):x;
const isZ=x=>x.n.length===1&&x.n[0]===0n;
const le=(x,y)=>sub(y,x).n.at(-1)>=0n;
const dot=(a,b)=>sum(...a.flatMap((x,i)=>isZ(x)||isZ(b[i])?[]:[mul(x,b[i])]));
const av=(A,v)=>A.map(row=>dot(row,v)),va=(v,A)=>A.map((_,j)=>dot(v,A.map(r=>r[j])));
const had=(a,b)=>a.map((x,i)=>mul(x,b[i])),zeros=n=>Array.from({length:n},()=>Array(n).fill(Z));
function forms(A,b){
 const n=b.length,one=Array(n).fill(O),c=av(A,one),d=av(A,c),g=av(A,c.map(x=>pow(x,2))),e=av(A,d),ell=va(b,A),L=A.map(row=>sum(...row.map(absF)));
 const B=c.reduce((m,x)=>le(m,absF(x))?absF(x):m,Z),absb=b.map(absF),absA=A.map(row=>row.map(absF));
 const Q=[dot(absb,one)];let z=one;for(let k=1;k<=4;k++){z=av(absA,z);Q.push(dot(absb,z));}
 const U=dot(had(absb,L),d.map(absF)),G=dot(had(absb,L),g.map(absF)),E=dot(had(absb,L),e.map(absF));
 const J=dot(had(ell.map(absF),L),d.map(absF)),T=dot(L,va(had(b,d),A).map(absF));
 return {c,d,g,e,L,B,Q,vals:[U,G,E,J,T]};
}
// Independent dual evaluation of all elementary-weight polynomials of interest.
const D=(x,d=Z)=>({x,d}),DA=(a,b)=>D(add(a.x,b.x),add(a.d,b.d)),DM=(a,b)=>D(mul(a.x,b.x),add(mul(a.d,b.x),mul(a.x,b.d)));
const DP=(x,n)=>{let r=D(O);while(n--)r=DM(r,x);return r};
const ds=v=>v.reduce(DA,D(Z)),dd=(a,b)=>ds(a.flatMap((x,i)=>isZ(x.x)&&isZ(x.d)||isZ(b[i].x)&&isZ(b[i].d)?[]:[DM(x,b[i])]));
const dav=(A,v)=>A.map(row=>dd(row,v)),dh=(a,b)=>a.map((x,i)=>DM(x,b[i]));
function dualWeights(A,b,where){
 const AA=A.map((row,i)=>row.map((x,j)=>D(x,where[0]===0&&where[1]===i&&where[2]===j?x:Z))),bb=b.map((x,i)=>D(x,where[0]===1&&where[1]===i?x:Z));
 const c=AA.map(ds),d=dav(AA,c),g=dav(AA,c.map(x=>DP(x,2))),e=dav(AA,d),c2=c.map(x=>DP(x,2));
 // grade4 mixed then grade5: cAc², cA²c, A(cAc), (Ac)², c²Ac, c⁴, Ac³, A²c², A⁴1.
 const vec=[dh(c,d),dh(c,g),dh(c,e),dav(AA,dh(c,d)),dh(d,d),dh(c2,d),c.map(x=>DP(x,4)),dav(AA,c.map(x=>DP(x,3))),dav(AA,g),dav(AA,e)];
 return vec.map(v=>dd(bb,v).d);
}
function checkBounds(A,b){
 const n=b.length,{B,Q,vals:[U,G,E,J,T]}=forms(A,b),[Q0,Q1,Q2,Q3,Q4]=Q;
 let k=Array(10).fill(Z),count=0;
 function get(w){let a=dualWeights(A,b,w);k=k.map((x,i)=>add(x,absF(a[i])));count+=a.length;}
 for(let i=0;i<n;i++){get([1,i]);for(let j=0;j<i;j++)get([0,i,j]);}
 const B2=pow(B,2),B3=pow(B,3);
 const targets=[U,G,E,J,mul(C(2),T)];
 const rem=[sum(prod(C(2),B2,Q1),mul(B,Q2)),sum(prod(C(2),B3,Q1),prod(C(2),B2,Q2)),sum(prod(C(3),B2,Q2),mul(B,Q3)),sum(prod(C(3),B2,Q2),mul(B,Q3)),prod(C(3),B,U)];
 for(let i=0;i<5;i++)assert(le(absF(sub(k[i],targets[i])),rem[i]),"isolation bound "+i);
 const upp=[
 sum(prod(C(2),B,U),prod(C(2),B3,Q1),mul(B2,Q2)),
 sum(mul(pow(B,4),Q0),prod(C(4),B3,Q1)),
 sum(prod(C(2),B3,Q1),prod(C(3),B2,Q2)),
 sum(prod(C(3),B2,Q2),prod(C(2),B,Q3)),
 mul(C(5),Q4)
 ];
 for(let i=0;i<5;i++)assert(le(k[i+5],upp[i]),"other grade5 bound "+i);
 return count;
}
let checks=0,tables=0;
for(let n=2;n<=6;n++)for(let seed=1;seed<=7;seed++){
 const A=zeros(n),b=Array.from({length:n},(_,i)=>C(((seed*7+i*11)%17)-8,(i+1)%4+1));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)A[i][j]=C(((seed*13+i*7+j*11)%19)-9,(i+j)%4+1);
 checks+=checkBounds(A,b);tables++;
}
function makeTrees(K){
 const t=[{n:1,children:[]}];
 for(let n=2;n<=K;n++){
  const upto=t.length,children=[];
  function visit(rem,i){if(!rem){t.push({n,children:children.slice()});return}
   for(let j=i;j<upto&&t[j].n<=rem;j++){children.push(j);visit(rem-t[j].n,j);children.pop();}}
  visit(n-1,0);
 }
 return t;
}
const kinds=["U","G","E","J","T"],X2=pow(M,2),x=C(1,5),y=C(2,5),a=C(3,5),u=C(4,5),z=C(1,7);
const vG=[div(O,mul(x,y)),neg(div(O,mul(x,sub(y,x)))),div(O,mul(y,sub(y,x)))],
 vU=[neg(div(add(x,y),mul(x,y))),div(y,mul(x,sub(y,x))),neg(div(x,mul(y,sub(y,x))))];
function gadget(kind,K){
 let A=[],b=[],clocks=[];
 function stage(edges,clock,weight=Z){
  const idx=A.length,row=Array(idx+1).fill(Z);
  for(let [j,w] of edges)row[j]=add(row[j],w);
  A.push(row);b.push(weight);clocks.push(clock);return idx;
 }
 stage([],Z);
 const P=stage([[0,x]],x);
 let Q,R;
 if(["U","G","T"].includes(kind))Q=stage([[0,y]],y);
 if(kind==="E")Q=stage([[P,x]],x);
 if(kind==="T")R=stage([[0,z]],z);
 const eps=div(O,pow(M,kind==="T"?5:3));
 for(let j=0;j<=K;j++){
  const X=mul(C(j+1),X2),mu=mul(eps,C((j%2?-1n:1n)*choose(K,j)));
  if(kind==="U"||kind==="G"||kind==="T"){
   const v=kind==="U"?vU:vG;
   const H=stage([[0,add(a,mul(X,v[0]))],[P,mul(X,v[1])],[Q,mul(X,v[2])]],a,kind==="T"?Z:mu);
   if(kind==="T")stage([[H,X],[R,sub(u,X)]],u,mu);
  } else if(kind==="E"){
   stage([[0,a],[Q,X],[P,neg(X)]],a,mu);
  } else {
   const H=stage([[0,sub(a,X)],[P,X]],a);stage([[H,u]],u,mu);
  }
 }
 A=A.map(row=>row.concat(Array(A.length-row.length).fill(Z)));
 return {A,b,clocks};
}
function degree(x){return isZ(x)?-Infinity:x.n.length-x.d.length;}
function frac(x){assert(x.n.length===1&&x.d.length===1,"constant");return x.n[0]+"/"+x.d[0]}
function run(kind,K){
 const {A,b,clocks}=gadget(kind,K),N=b.length,f=forms(A,b),index=kinds.indexOf(kind);
 assert(f.c.every((c,i)=>eq(c,clocks[i])),"fixed clocks");
 for(let q of f.Q)assert(degree(q)<=-1,"chain absolute contribution "+kind);
 for(let i=0;i<5;i++)assert(i===index?degree(f.vals[i])===1:degree(f.vals[i])<=0,"independent direction "+kind+" "+i+" degree "+degree(f.vals[i]));
 const top=f.vals[index],leading=C(top.n.at(-1),top.d.at(-1));assert(le(O,leading)||!isZ(leading)&&le(Z,leading),"positive limit");
 const ps=[f.c,f.d,f.g,f.e];
 for(let i=0;i<N;i++)for(let j=0;j<i;j++)assert(ps.some(v=>!eq(v[i],v[j])),"distinct profiles "+kind+" "+i+" "+j);
 let live=b.map(w=>!isZ(w));for(let i=N-1;i>=0;i--)if(live[i])for(let j=0;j<i;j++)if(!isZ(A[i][j]))live[j]=true;
 assert(live.every(Boolean),"live stages");
 const trees=makeTrees(K),phi=[],one=Array(N).fill(O),paths=A.map(row=>row.flatMap((w,j)=>isZ(w)?[]:[[j,w]]));
 const sparseAv=v=>paths.map(row=>sum(...row.map(([j,w])=>mul(w,v[j]))));
 for(let t of trees){
  let y=one;
  for(let j of t.children)y=had(y,sparseAv(phi[j]));
  phi.push(y);assert(eq(dot(b,y),Z),"finite prefix "+kind+" "+t.n);
 }
 const maxlen=4;let d=one;for(let k=0;k<maxlen;k++)d=sparseAv(d);
 assert(d.every(isZ),"no 4-edge module paths");
 return kind+", K="+K+": "+N+" stages including shared origin, "+trees.length+" exact prefix cancellations, growing row / m -> "+frac(leading)+".";
}
const lines=["PASS: "+tables+" rational tableaux, "+checks+" independently evaluated dual relative derivative terms, all grade4/5 isolation and bound inequalities."];
for(let K of [6,9])for(let kind of kinds)lines.push(run(kind,K));
const receipt=lines.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
