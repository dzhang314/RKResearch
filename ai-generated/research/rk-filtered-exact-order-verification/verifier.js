"use strict";

function check(A, b, p, prime) {
 if (!Number.isSafeInteger(prime) || prime < 2 || prime > 2 ** 26)
   throw new RangeError("Expected a prime at most 2^26");
 for (let d = 2; d * d <= prime; d++)
   if (prime % d === 0) throw new RangeError("Modulus is composite");
 if (!Number.isSafeInteger(p) || p < 1 || p >= prime)
   throw new RangeError("Expected 1 <= order < prime");
 const isResidue = a => Number.isSafeInteger(a) && 0 <= a && a < prime;
 if (!Array.isArray(b) || !b.length || !Array.from(b).every(isResidue) ||
     !Array.isArray(A) || A.length !== b.length ||
     !Array.from(A).every(row => Array.isArray(row) && row.length === b.length && Array.from(row).every(isResidue)))
   throw new TypeError("Expected a square tableau and canonical integer residues");
 const mod=x=>((x%prime)+prime)%prime;
 const s=b.length,dim=s+p;
 const inverses=Array.from({length:p+1},(_,k)=>k===0?0:inverse(k));
 function inverse(a){
   let [x,y,u,v]=[prime,mod(a),0,1];
   while(y){const q=Math.floor(x/y);[x,y,u,v]=[y,x-q*y,v,u-q*v];}
   if(x!==1)throw Error("Nonunit pivot or order factorial");
   return mod(u);
 }
 const buckets=Array.from({length:p},()=>[]),witnesses=[],echelon=Array(dim).fill(null);
 let processed=0;
 const schedule=(grade,op,i,j)=>{
   if(grade<p)buckets[grade].push({grade,op,i,j});
 };
 schedule(0,"leaf");
 for(let g=0;g<p;g++)for(const action of buckets[g]){
    const {op,i,j}=action;
    let actual,exact;
    if(op==="leaf"){actual=b.map(()=>1);exact=1;}
    else if(op==="extend"){
       const v=witnesses[i];
       actual=A.map(row=>row.reduce((q,a,k)=>mod(q+a*v.actual[k]),0));
       exact=mod(v.exact*inverses[g]);
    } else {
       const v=witnesses[i],w=witnesses[j];
       actual=v.actual.map((x,k)=>mod(x*w.actual[k]));
       exact=mod(v.exact*w.exact);
    }
    processed++;
    const v=[...actual,...Array(p).fill(0)];v[s+g]=exact;
    let pivot=-1;
    for(let k=0;k<dim;k++)if(v[k]){
       const old=echelon[k];
       if(!old){pivot=k;break;}
       const a=v[k];
       for(let q=k;q<dim;q++)v[q]=mod(v[q]-a*old[q]);
    }
    if(pivot<0)continue;
    const a=inverse(v[pivot]);for(let k=pivot;k<dim;k++)v[k]=mod(v[k]*a);
    echelon[pivot]=v;
    const id=witnesses.length;
    witnesses.push({...action,actual,exact});
    const residual=mod(actual.reduce((z,x,k)=>mod(z+x*b[k]),0)-exact*inverses[g+1]);
    if(residual)return {firstFailure:g+1,residual,processed,basis:id+1,witnesses};
    schedule(g+1,"extend",id);
    for(let j=1;j<=id;j++)schedule(g+witnesses[j].grade,"merge",id,j);
 }
 return {firstFailure:null,processed,basis:witnesses.length,witnesses};
}
// Rooted-tree codes: a leaf is [], and [codes...] lists the children of a root.
function failureTree(result) {
 if (result.firstFailure === null) return null;
 const cache = new Map();
 function expand(i) {
   if (!cache.has(i)) {
     const {op, i: a, j: b} = result.witnesses[i];
     cache.set(i, op === "leaf" ? [] : op === "extend" ? [expand(a)] : [...expand(a), ...expand(b)]);
   }
   return cache.get(i);
 }
 return expand(result.witnesses.length - 1);
}
module.exports = { check, failureTree };
