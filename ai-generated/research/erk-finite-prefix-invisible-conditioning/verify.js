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

function makeTrees(K){
 const trees=[{n:1,children:[],fac:1n}];
 for(let n=2;n<=K;n++){
  const upto=trees.length,children=[];
  function visit(rem,min){
   if(!rem){let fac=BigInt(n);for(let i of children)fac*=trees[i].fac;
     trees.push({n,children:children.slice(),fac});return}
   for(let i=min;i<upto&&trees[i].n<=rem;i++){children.push(i);visit(rem-trees[i].n,i);children.pop();}
  }
  visit(n-1,0);
 }
 return trees;
}
const dot=(a,b)=>sum(...a.map((x,i)=>mul(x,b[i])));
const degree=x=>x.n.length-1; // all expressions have a constant denominator
function run(d,K){
 const trees=makeTrees(K),N=d+2,q=Math.floor((K-1)/d),R=q+2;
 const xi=Array.from({length:d},(_,i)=>C(i+1,d+2)),a=C(d+1,d+2),w=div(a,C(d));
 const v=xi.map((x,i)=>div(O,prod(...xi.filter((_,j)=>i!==j).map(y=>sub(x,y)))));
 for(let k=0;k<d;k++)assert(eq(dot(v,xi.map(x=>pow(x,k))),k===d-1?O:Z),"moment "+k);
 const mu=Array.from({length:R},(_,r)=>C((r%2?-1n:1n)*choose(q+1,r)));
 for(let k=0;k<=q;k++)assert(eq(sum(...mu.map((x,r)=>mul(x,C(BigInt(r+1)**BigInt(k))))),Z),"difference "+k);
 const rows=mu.map((_,r)=>v.map(x=>add(w,prod(C(r+1),M,x))));
 for(let row of rows)assert(eq(sum(...row),a),"clock");
 const phi=trees.map(t=>xi.map(x=>t.children.every(i=>i===0)?pow(x,t.n-1):Z));
 const L=rows.map(row=>phi.map(P=>dot(row,P)));
 let low=0,target=null,checks=0;

 const other=(r,t,k)=>prod(...t.children.filter((_,l)=>l!==k).map(i=>L[r][i]));
 const derRow=(r,j,t)=>mul(rows[r][j],sum(...t.children.map((i,k)=>mul(phi[i][j],other(r,t,k)))));
 function derPred(j,t){
  return sum(...rows.map((row,r)=>{
   const s=sum(...t.children.map((i,k)=>prod(C(trees[i].n-1),phi[i][j],other(r,t,k))));
   return prod(mu[r],row[j],s);
  }));
 }
 const bush=trees.findIndex(t=>t.n===d&&t.children.every(i=>i===0));
 for(let t of trees){
  const values=rows.map((_,r)=>prod(...t.children.map(i=>L[r][i])));
  assert(values.every(x=>degree(x)<=Math.floor((t.n-1)/d)),"degree");
  assert(eq(dot(mu,values),Z),"prefix");
  if(t.n<=N-1){
   low++;
   for(let r=0;r<R;r++){
    assert(degree(mul(mu[r],values[r]))<=1,"output degree");checks++;
    for(let j=0;j<d;j++){assert(degree(mul(mu[r],derRow(r,j,t)))<=1,"row derivative grade "+t.n);checks++;}
   }
   for(let j=0;j<d;j++){assert(degree(derPred(j,t))<=1,"precursor derivative grade "+t.n);checks++;}
  }
  if(t.n===N&&t.children.length===2&&t.children[0]===0&&t.children[1]===bush){
   target=mul(C(t.fac),mul(mu[0],derRow(0,0,t)));
   assert(t.fac===BigInt(N*d)&&degree(target)===2,"target derivative grade");
   assert(eq(RF([target.n[2]],target.d),mul(C(N*d),v[0])),"target leading");checks++;
  }
 }
 assert(target!==null,"find target");
 const targetLeading=RF([target.n[2]],target.d);
 function frac(x){return x.n[0]+"/"+x.d[0]}
 return "d="+d+", K="+K+", "+trees.length+" tree-prefix identities, "+low+" lower trees, "+checks+" gradient-degree checks, target leading coefficient "+frac(targetLeading)+".";
}
const lines=["PASS: exact polynomial finite-prefix null modules, all lower relative derivative degrees at most one, and quadratic mixed-tree relative derivative."];
for(const [d,K] of [[2,5],[2,10],[3,8],[4,9],[5,10],[6,11],[8,12]])lines.push(run(d,K));
const receipt=lines.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
