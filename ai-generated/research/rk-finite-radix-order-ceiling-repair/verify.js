"use strict";
const z=[0n,1n],o=[1n,1n],abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],aq=a=>[abs(a[0]),a[1]],assert=(s,m)=>{if(!s)throw Error(m)};
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),fmt=a=>a[0]+"/"+a[1],pow=(a,k)=>{let x=o;while(k--)x=mul(x,a);return x};

const method=(name,A,b)=>({name,A:A.map(row=>row.map(x=>Array.isArray(x)?Q(...x):Q(x))),b:b.map(x=>Array.isArray(x)?Q(...x):Q(x))});
const cases=[
 method("Ralston2",[[0,0],[[2,3],0]],[[1,4],[3,4]]),
 method("signed two-stage",[[0,0],[[1,3],0]],[[-1,2],[3,2]]),
 method("classical RK4",[[0,0,0,0],[[1,2],0,0,0],[0,[1,2],0,0],[0,0,1,0]],[[1,6],[1,3],[1,3],[1,6]]),
 method("three-eighths",[[0,0,0,0],[[1,3],0,0,0],[[-1,3],1,0,0],[1,-1,1,0]],[[1,8],[3,8],[3,8],[1,8]]),
 method("SSPRK3",[[0,0,0],[1,0,0],[[1,4],[1,4],0]],[[1,6],[1,6],[2,3]]),
 method("zero first weight",[[0,0,0],[[1,3],0,0],[[2,3],0,0]],[0,[1,2],[1,2]])
];
function dyadic(x,k,down=false){let d=1n<<BigInt(k),n=x[0]*d,den=x[1],i=n/den,r=n%den;
 if(down){if(r<0n)i--;return Q(i,d);}
 if(2n*abs(r)>den||(2n*abs(r)===den&&abs(i)%2n))i+=n<0n?-1n:1n;
 return Q(i,d);
}
const c=A=>A.map(sum),isDyadic=x=>(x[1]&(x[1]-1n))===0n,half=Q(1,2);
function verifyOrder2(A,b){assert(eq(sum(b),o)&&eq(dot(b,c(A)),half),"exact repaired grades");assert(A.flat().concat(b).every(isDyadic),"dyadic coefficients");}
function repair(A,b){
 const n=b.length,e1=sub(o,sum(b)),e2=sub(half,dot(b,c(A))),B=b.slice();B[0]=add(B[0],sub(e1,e2));B.push(e2);
 const AA=A.map(row=>row.concat([z]));AA.push(Array.from({length:n+1},(_,i)=>i===0?o:z));return [AA,B];
}
function positiveRepair(m,k){
 const A=m.A.map(row=>row.map(x=>dyadic(x,k,true))),cc=c(A),b=m.b.map(x=>dyadic(x,k,true));
 let N=sum(b.slice(1).map((x,i)=>mul(x,sub(o,cc[i+1]))));
 if(lt(half,N)){const l=dyadic(div(half,N),k,true);for(let i=1;i<b.length;i++)b[i]=mul(b[i],l);}
 let M=sum(b.slice(1).map((x,i)=>mul(x,cc[i+1])));N=sum(b.slice(1).map((x,i)=>mul(x,sub(o,cc[i+1]))));
 b[0]=sub(half,N);b.push(sub(half,M));
 const n=A.length,AA=A.map(row=>row.concat([z]));AA.push(Array.from({length:n+1},(_,i)=>i===0?o:z));
 assert(AA.flat().concat(b).every(x=>x[0]>=0n)&&c(AA).every(x=>!lt(o,x)),"positive bounded repair");
 verifyOrder2(AA,b);return [AA,b];
}
function maxDist(m,A,b){
 let r=z;
 for(let i=0;i<m.b.length;i++){const x=aq(sub(b[i],m.b[i]));if(lt(r,x))r=x;for(let j=0;j<m.b.length;j++){const y=aq(sub(A[i][j],m.A[i][j]));if(lt(r,y))r=y;}}
 if(lt(r,aq(b.at(-1))))r=aq(b.at(-1));return r;
}
let checks=0,posChecks=0,rows=[];
for(let m of cases){
 assert(eq(sum(m.b),o)&&eq(dot(m.b,c(m.A)),half),"base order2");
 let ds=[],ps=[];
 for(let k of [4,8,16,32]){
  const A=m.A.map(row=>row.map(x=>dyadic(x,k))),b=m.b.map(x=>dyadic(x,k));
  const [AA,B]=repair(A,b);verifyOrder2(AA,B);checks++;ds.push(fmt(maxDist(m,AA,B)));
  if(m.A.flat().concat(m.b).every(x=>x[0]>=0n)&&c(m.A).every(x=>!lt(o,x))){const [P,p]=positiveRepair(m,k);ps.push(fmt(maxDist(m,P,p)));posChecks++;}
 }
 rows.push({method:m.name,meshBits:[4,8,16,32],maxAugmentedCoefficientDistance:ds,positiveRepairDistance:ps});
}
// Sample arithmetic radix ceilings, using only prime divisibility of integers.
function prime(n){if(n<2)return false;for(let j=2;j*j<=n;j++)if(n%j===0)return false;return true;}
const radices=[2,3,6,10,30,210].map(B=>{let q=2;while(!prime(q)||B%q===0)q++;return [B,q-1];});
const receipt=JSON.stringify({checks,posChecks,radices,rows});
if(typeof text==="function")text(receipt);else console.log(receipt);
