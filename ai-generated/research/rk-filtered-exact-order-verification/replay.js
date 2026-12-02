"use strict";
const assert = require("node:assert/strict");
const { check, failureTree } = require("./verifier.js");

function exhaustive(A,b,p,prime){
 const mod=x=>((x%prime)+prime)%prime;
 const one=b.map(()=>1);
 const apply=v=>A.map(row=>mod(row.reduce((z,a,i)=>z+a*v[i],0)));
 const dot=v=>mod(v.reduce((z,a,i)=>z+a*b[i],0));
 const all=[{size:1,density:1,extension:apply(one)}];
 if(dot(one)!==1)return 1;
 for(let size=2;size<=p;size++){
   const start=all.length;
   let failed=false;
   function visit(rem,first,density,v){
      if(!rem){
        const d=mod(density*size);
        if(mod(dot(v)*d)!==1){failed=true;return;}
        all.push({size,density:d,extension:apply(v)});
        return;
      }
      for(let i=first;!failed&&i<start&&all[i].size<=rem;i++){
         visit(rem-all[i].size,i,mod(density*all[i].density),v.map((x,k)=>mod(x*all[i].extension[k])));
      }
   }
   visit(size-1,0,1,one);
   if(failed)return size;
 }
 return null;
}
function dirkMidpoint(m,prime){
 const mod=x=>((x%prime)+prime)%prime;
 const inv=x=>{
   for(let i=1;i<prime;i++)if(mod(i*x)===1)return i;
   throw Error("root denominator");
 };
 const nodes=Array.from({length:m},(_,i)=>inv((i+1)**2));
 const b=[],A=[];
 const s=m*(m+1)/2;
 for(let j=0;j<m;j++){
    const weight=nodes.reduce((a,x,i)=>i===j?a:mod(a*(-x)*inv(nodes[j]-x)),1);
    const first=b.length;
    for(let k=0;k<=j;k++){
      const row=Array(s).fill(0);
      for(let c=first;c<A.length;c++)row[c]=inv(j+1);
      row[A.length]=inv(2*(j+1));
      A.push(row);b.push(mod(weight*inv(j+1)));
    }
 }
 return {A,b};
}

const small = {"A":[[127,0,0,0,0,0,0,0,0,0,0,0,0],[169,127,0,0,0,0,0,0,0,0,0,0,0],[85,0,127,0,0,0,0,0,0,0,0,0,0],[0,101,140,127,0,0,0,0,0,0,0,0,0],[0,181,112,0,127,0,0,0,0,0,0,0,0],[188,51,33,73,98,127,0,0,0,0,0,0,0],[0,55,175,41,94,42,127,0,0,0,0,0,0],[0,162,147,32,1,123,0,127,0,0,0,0,0],[0,35,156,171,148,131,31,176,127,0,0,0,0],[0,38,192,81,121,9,110,131,0,127,0,0,0],[0,111,88,18,83,31,9,54,138,156,127,0,0],[0,46,191,124,133,60,159,24,125,6,0,127,0],[0,14,62,22,46,54,173,72,140,37,56,36,127]],"b":[0,0,0,101,100,0,63,124,112,136,178,186,159]};
const prime = 193;
const expectation = [
 [small,9,null,88,21], [small,10,10,89,22],
 [dirkMidpoint(10,prime),20,null,1134,74],
 [dirkMidpoint(10,prime),21,21,1135,75],
];
for(const [tableau,p,failure,count,rank] of expectation) {
 const {A,b}=tableau;
 const result=check(A,b,p,prime);
 const {firstFailure,residual,processed,basis}=result;
 const tree=failureTree(result);
 if (tree !== null) {
   const mod=x=>((x%prime)+prime)%prime;
   function evalLiteral(t) {
     const sub=t.map(evalLiteral);
     const size=1+sub.reduce((n,c)=>n+c.size,0);
     const density=sub.reduce((d,c)=>mod(d*c.density),size);
     const vector=b.map((_,i)=>sub.reduce((v,c)=>mod(v*A[i].reduce((sum,a,j)=>mod(sum+a*c.vector[j]),0)),1));
     return { size, density, vector };
   }
   const {size,density,vector}=evalLiteral(tree);
   const elementary=mod(b.reduce((sum,bi,i)=>mod(sum+bi*vector[i]),0));
   assert.equal(size,firstFailure);
   assert.equal(mod((elementary-residual)*density),1);
   assert.notEqual(residual,0);
 }
 if(firstFailure!==failure||processed!==count||basis!==rank)throw Error("Unexpected verification trace");
 if(p<=10 && exhaustive(A,b,p,prime)!==failure)throw Error("Exhaustive check disagrees");
 console.log(JSON.stringify({stages:b.length,p,firstFailure,residual,processed,basis}));
}
for(let m=1;m<=5;m++) {
 const {A,b}=dirkMidpoint(m,prime);
 if(check(A,b,2*m+1,prime).firstFailure!==exhaustive(A,b,2*m+1,prime))throw Error("Midpoint cross-check failed");
}
let rng=23;
const rnd=()=>{rng=(Math.imul(1664525,rng)+1013904223)|0;return (rng>>>0)%193;};
for(let i=0;i<30;i++){
 const {A,b}=dirkMidpoint(i%4+1,prime);
 if(i%3===0)A[i%A.length][i%A.length]=rnd();
 if(i%3===1)b[i%b.length]=rnd();
 if(i%3===2)A[i%A.length][0]=0;
 if(check(A,b,9,prime).firstFailure!==exhaustive(A,b,9,prime))throw Error("Mutation cross-check failed");
}

function rootedTreeCensus(p) {
 const coefficients=Array(p).fill(0n);
 coefficients[0]=1n;
 let total=0n;
 for (let n=1;n<=p;n++) {
   const count=coefficients[n-1];
   total+=count;
   // Each rooted tree on n vertices can occur with arbitrary multiplicity as a child.
   const old=coefficients.slice();
   let multiplicity=1n;
   for (let k=1;k*n<p;k++) {
     multiplicity=multiplicity*(count+BigInt(k-1))/BigInt(k);
     for (let i=k*n;i<p;i++) coefficients[i]+=multiplicity*old[i-k*n];
   }
 }
 return total;
}
assert.equal(rootedTreeCensus(9),486n);
assert.equal(rootedTreeCensus(20),20247374n);
assert.throws(()=>check([[0]],[1],1,15),/composite/);
assert.throws(()=>check([[0]],[1],2,2),/order/);
assert.throws(()=>check([[0]],[193],1,193),/tableau/);
// Largest prime below the arithmetic cap: use genuinely large entries.
assert.equal(check([[67108858]],[1],2,67108859).firstFailure,2);
console.log("Exact census, failing-tree re-evaluations, and independent exhaustive cross-checks passed.");
