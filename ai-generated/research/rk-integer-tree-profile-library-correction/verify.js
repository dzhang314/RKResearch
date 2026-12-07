"use strict";
const z=[0n,1n],o=[1n,1n],abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],aq=a=>[abs(a[0]),a[1]],assert=(s,m)=>{if(!s)throw Error(m)};
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),fmt=a=>a[0]+"/"+a[1],pow=(a,k)=>{let x=o;while(k--)x=mul(x,a);return x};

function fact(n){let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f;}
function trees(p){
 let t=[{n:1,cs:[],fac:1n,sigma:1n,key:"()"}];
 for(let n=2;n<=p;n++){
  let upto=t.length,cs=[];
  function visit(rem,i){
   if(!rem){let fac=BigInt(n),sigma=1n,cnt={};
    for(let j of cs){fac*=t[j].fac;sigma*=t[j].sigma;cnt[j]=(cnt[j]||0)+1;}
    for(let m of Object.values(cnt))sigma*=fact(m);
    t.push({n,cs:cs.slice(),fac,sigma,key:"("+cs.map(j=>t[j].key).join("")+")"});return;}
   for(let j=i;j<upto&&t[j].n<=rem;j++){cs.push(j);visit(rem-t[j].n,j);cs.pop();}
  }visit(n-1,0);
 }return t;
}
function library(p){
 const t=trees(p),N=t.length,ids=new Map(t.map((u,i)=>[u.key,i])),A=Array.from({length:N},()=>Array(N).fill(0n));
 for(let i=0;i<N;i++)for(let j of t[i].cs)A[i][j]++;
 const phi=[];
 for(let v of t){
  let y=Array(N).fill(1n);
  for(let u of v.cs)y=y.map((x,i)=>x*A[i].reduce((s,a,j)=>s+a*phi[u][j],0n));
  phi.push(y);
 }
 const H=Array.from({length:N},(_,i)=>phi.map(v=>v[i])),U=Array.from({length:N},()=>Array(N).fill(0n)),occ=[];
 for(let i=0;i<N;i++){
  let edge=0;
  function expand(k){return {type:k,children:t[k].cs.map(j=>{let e=edge++;return {edge:e,node:expand(j)};})};}
  const root=expand(i);assert(edge===t[i].n-1,"edge occurrences");occ.push(root);
  function prune(v,mask){
   const child=v.children.filter(c=>mask&(1<<c.edge)).map(c=>prune(c.node,mask)).sort((a,b)=>a-b);
   const k=ids.get("("+child.map(j=>t[j].key).join("")+")");assert(k!==undefined,"pruned type");return k;
  }
  for(let F=0;F<(1<<edge);F++){
   let n=0;for(let g=F;g;g>>=1)n+=g&1;
   U[i][prune(root,F)]+=((edge-n)%2?-1n:1n);
  }
  assert(U[i][i]===1n&&U[i].slice(i+1).every(x=>!x),"unit triangular transform");
 }
 const D=U.map(row=>Array.from({length:N},(_,j)=>row.reduce((s,a,i)=>s+a*H[i][j],0n)));
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
  if(t[j].n<t[i].n||t[j].n===t[i].n&&i!==j)assert(D[i][j]===0n,"surjection triangle");
  if(i===j)assert(D[i][i]===t[i].sigma,"automorphism diagonal");
 }
 return {t,A,H,U,D,occ};
}
// Independent counting of image-edge masks, retaining repeated child occurrences.
function checkHom(lib){
 const {t,D,H,occ}=lib;
 function maps(k,v){
  let out=new Map([[0,1n]]);
  for(let j of t[k].cs){
   let choices=new Map();
   for(let c of v.children)for(let [mask,w] of maps(j,c.node)){
    let M=mask|(1<<c.edge);choices.set(M,(choices.get(M)||0n)+w);
   }
   let next=new Map();
   for(let [a,m]of out)for(let [b,n] of choices)next.set(a|b,(next.get(a|b)||0n)+m*n);
   out=next;
  }
  return out;
 }
 for(let i=0;i<t.length;i++)for(let j=0;j<t.length;j++){
  const d=maps(j,occ[i]),full=(1<<(t[i].n-1))-1;
  assert([...d.values()].reduce((s,x)=>s+x,0n)===H[i][j],"hom count");
  assert((d.get(full)||0n)===D[i][j],"edge-surjective count");
 }
 return t.length**2;
}
function detBareiss(A){
 let n=A.length,B=A.map(row=>row.slice()),prev=1n,sgn=1n;
 for(let k=0;k<n-1;k++){
  let r=k;while(r<n&&!B[r][k])r++;if(r===n)return 0n;
  if(r!==k){[B[r],B[k]]=[B[k],B[r]];sgn=-sgn;}
  const p=B[k][k];
  for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){let v=B[i][j]*p-B[i][k]*B[k][j];assert(v%prev===0n,"Bareiss division");B[i][j]=v/prev;}
  for(let i=k+1;i<n;i++)B[i][k]=0n;prev=p;
 }
 return sgn*B[n-1][n-1];
}

// Contract selected *occurrence* edges of the source tree (diagonal stays).
function contractionData(lib){
 const {t,occ}=lib,ids=new Map(t.map((u,i)=>[u.key,i]));
 const cols=[];
 for(let i=0;i<t.length;i++){
  function children(node,mask){
   let out=[];
   for(let c of node.children){
    const ch=children(c.node,mask);
    if(mask&(1<<c.edge))out.push(...ch);
    else {let j=ids.get("("+ch.map(k=>t[k].key).join("")+")");assert(j!==undefined,"contracted child");out.push(j);}
   }
   return out.sort((a,b)=>a-b);
  }
  let column=new Map(),edge=t[i].n-1;
  for(let F=0;F<(1<<edge);F++){
   let n=0;for(let g=F;g;g>>=1)n+=g&1;
   const ch=children(occ[i],F),j=ids.get("("+ch.map(k=>t[k].key).join("")+")");
   assert(j!==undefined&&t[j].n===t[i].n-n,"contraction size");
   let k=j+":"+n;column.set(k,(column.get(k)||0n)+1n);
  }
  cols.push([...column].map(([k,w])=>{let [j,n]=k.split(":").map(Number);return {j,n,w};}));
 }
 return cols;
}
const padd=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n));
function pmul(a,b){let r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return r;}
function checkShift(lib){
 const {t,H,shift}=lib,N=t.length,phi=[];
 // Independent actual stage recursion with polynomials in gamma.
 for(let v of t){
  let y=Array.from({length:N},()=>[1n]);
  for(let u of v.cs)y=y.map((x,i)=>{
   let b=[0n];for(let j of t[i].cs)b=padd(b,phi[u][j]);
   return pmul(x,padd(b,[0n,...phi[u][i]]));
  });
  phi.push(y);
 }
 for(let j=0;j<N;j++)for(let i=0;i<N;i++){
  const want=Array(t[j].n).fill(0n);
  for(let q of shift[j])want[q.n]+=q.w*H[i][q.j];
  const got=phi[j][i];assert(Array.from({length:Math.max(want.length,got.length)},(_,k)=>(want[k]||0n)===(got[k]||0n)).every(Boolean),"shift polynomial");
 }
 return N*N;
}
function unshift(lib,e,gamma){
 // solve z^T T_gamma=e^T; only nonempty contractions are earlier.
 let y=[];
 for(let j=0;j<lib.t.length;j++)y.push(sub(e[j],sum(lib.shift[j].filter(q=>q.n>0).map(q=>mul(mul(Q(q.w),pow(gamma,q.n)),y[q.j])))));
 return y;
}
function solveProfile(lib,e,rho){
 const {t,D,U,H}=lib,N=t.length,er=e.map((x,j)=>div(x,pow(rho,t[j].n-1))),y=[];
 for(let j=0;j<N;j++)y.push(div(sub(er[j],sum(y.map((x,i)=>mul(x,Q(D[i][j]))))),Q(t[j].sigma)));
 const w=Array.from({length:N},(_,j)=>sum(y.map((x,i)=>mul(x,Q(U[i][j])))));
 for(let j=0;j<N;j++)assert(eq(mul(pow(rho,t[j].n-1),sum(w.map((x,i)=>mul(x,Q(H[i][j]))))),e[j]),"profile correction");
 return w;
}
const dotSparse=(a,b)=>sum(a.flatMap((x,i)=>x[0]&&b[i][0]?[mul(x,b[i])]:[]));
function weights(A,b,t){
 const phi=[],s=b.length;
 for(let v of t){
  let y=Array(s).fill(o);
  for(let u of v.cs)y=y.map((x,i)=>mul(x,dotSparse(A[i],phi[u])));
  phi.push(y);
 }
 return phi.map(v=>dotSparse(b,v));
}
function extrap(p){
 let A=[],b=[],st=0;
 for(let k=1;k<=p;k++){
  const l=Q(((p-k)%2?-1n:1n)*BigInt(k)**BigInt(p-1),fact(k-1)*fact(p-k));
  for(let i=0;i<k;i++){let row=Array(st+i+1).fill(z);for(let j=0;j<i;j++)row[st+j]=Q(1,k);A.push(row);b.push(mul(l,Q(1,k)));}
  st+=k;
 }return [A.map(row=>row.concat(Array(st-row.length).fill(z))),b];
}
function mesh(x,B,k){
 let d=BigInt(B)**BigInt(k),n=x[0]*d,den=x[1],i=n/den,r=n%den;
 if(2n*abs(r)>den||(2n*abs(r)===den&&abs(i)%2n))i+=n<0n?-1n:1n;
 return Q(i,d);
}
function inRadix(x,B){let d=x[1],g;while((g=gcd(d,BigInt(B)))>1n)d/=g;return d===1n;}
function repair(lib,A,b,rho,gamma=z){
 const {t,A:LA}=lib,s=b.length,N=t.length,total=s+N-1,old=weights(A,b,t);
 const w=solveProfile(lib,unshift(lib,t.map((v,j)=>sub(Q(1,v.fac),old[j])),gamma),rho);
 const AA=A.map(row=>row.concat(Array(N-1).fill(z))),bb=b.slice();bb[0]=add(bb[0],w[0]);
 for(let i=1;i<N;i++){
  const row=Array(total).fill(z);row[s+i-1]=gamma;
  for(let j=0;j<i;j++)if(LA[i][j])row[j===0?0:s+j-1]=mul(rho,Q(LA[i][j]));
  AA.push(row);bb.push(w[i]);
 }
 return [AA,bb,w];
}
function mod(a,N){a%=N;return a<0n?a+N:a;}
function invmod(a,N){let u=1n,v=0n,b=N;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}assert(a===1n,"unit mod N");return mod(u,N);}
function checkMod(lib,nn){
 const {t,D,U,H}=lib,N=BigInt(nn),n=t.length,e=t.map((_,i)=>mod(BigInt(i*i+3*i+7),N)),y=[];
 for(let j=0;j<n;j++){
  let v=e[j];for(let i=0;i<j;i++)v=mod(v-y[i]*D[i][j],N);
  y.push(mod(v*invmod(mod(t[j].sigma,N),N),N));
 }
 const w=Array.from({length:n},(_,j)=>mod(y.reduce((v,x,i)=>v+x*U[i][j],0n),N));
 for(let j=0;j<n;j++)assert(mod(w.reduce((v,x,i)=>v+x*H[i][j],0n),N)===e[j],"composite ring profile");
 return n;
}
const lines=[],libs=[];
for(let p=1;p<=8;p++){
 const lib=library(p);lib.shift=contractionData(lib);libs[p]=lib;const sh=checkShift(lib);
 let h=0,det=null;if(p<=6){h=checkHom(lib);det=detBareiss(lib.H);assert(det===lib.t.reduce((v,t)=>v*t.sigma,1n),"profile determinant");}
 lines.push("p="+p+": "+lib.t.length+" stages, triangular transform and exact diagonal; "+h+" independent hom/image-edge counts, "+sh+" polynomial diagonal-shift identities"+(det===null?".":", det="+det+"."));
}
let ringChecks=0;for(let [p,N]of [[3,9],[5,25],[7,49],[8,121]])ringChecks+=checkMod(libs[p],N);
lines.push("PASS: "+ringChecks+" arbitrary raw profile coordinates over composite rings, including p! nonunit but (p−1)! unit.");
let repairs=0,paidChecks=0;
for(let [p,B]of [[2,2],[3,6],[4,6],[5,30],[6,30]]){
 const [A,b]=extrap(p);for(let r of [1,2,3]){
  const rho=Q(1,BigInt(B)**BigInt(r)),k=(p+1)*r+4,AA=A.map(row=>row.map(x=>mesh(x,B,k))),bb=b.map(x=>mesh(x,B,k));
  const delta=Q(1,BigInt(B)**BigInt(k));
  // Deliberately perturb a live edge and weight: the ring's exact Euler coefficients
  // can already lie on the mesh, so unperturbed rounding would test no repair.
  AA.at(-1)[AA.length-2]=add(AA.at(-1)[AA.length-2],delta);bb[bb.length-1]=add(bb.at(-1),delta);
  const [A1,b1,w]=repair(libs[p],AA,bb,rho),t=trees(p+1),read=weights(A1,b1,t);assert(w.some(x=>x[0]),"nontrivial correction");
  for(let i=0;i<libs[p].t.length;i++){assert(eq(mul(Q(t[i].fac),read[i]),o),"paid repaired tree");paidChecks++;}
  assert(A1.flat().concat(b1).every(x=>inRadix(x,B)),"radix correction");
  const isChain=k=>t[k].cs.length===0||t[k].cs.length===1&&isChain(t[k].cs[0]);
  let chain=t.findIndex((u,i)=>u.n===p+1&&isChain(i));
  assert(chain>=0&&eq(read[chain],z),"next chain zero");
  assert(A1.length===b.length+libs[p].t.length-1,"merged origin");
  const maxw=w.map(aq).reduce((v,x)=>lt(v,x)?x:v,z);
  assert(!lt(pow(rho,2),maxw),"checked correction size");
  lines.push("repair p="+p+", radix="+B+", rho="+fmt(rho)+": "+A1.length+" stages, "+libs[p].t.length+" paid conditions, nonzero correction bounded by rho^2 exactly.");repairs++;
 }
}

// Repair actual lower-triangular and common-diagonal rational examples.
const imp=[
 {p:2,B:2,A:[[Q(1,4),z],[Q(1,2),Q(1,2)]],b:[Q(2,3),Q(1,3)],common:false},
 {p:2,B:2,A:[[Q(1,3),z],[o,Q(1,3)]],b:[Q(5,6),Q(1,6)],common:true}
];
// A fourth-order base with arbitrary rational common diagonal, then change radix.
{
 const p=4,lib=libs[p],gamma=Q(1,5),rho=Q(1,3),A=lib.A.map((r,i)=>r.map((a,j)=>i===j?gamma:mul(rho,Q(a))));
 const b=solveProfile(lib,unshift(lib,lib.t.map(t=>Q(1,t.fac)),gamma),rho);
 imp.push({p,B:6,A,b,common:true});
}
let implicitChecks=0;
for(let m of imp){
 const {p,B,A,b,common}=m,t=libs[p].t,orig=weights(A,b,t);
 assert(orig.every((x,i)=>eq(mul(Q(t[i].fac),x),o)),"implicit base paid");
 for(let r of [1,2]){
  const rho=Q(1,BigInt(B)**BigInt(r)),k=(p+1)*r+4,AA=A.map(row=>row.map(x=>mesh(x,B,k))),bb=b.map(x=>mesh(x,B,k)),gamma=AA[0][0];
  const [A1,b1,w]=repair(libs[p],AA,bb,rho,gamma),read=weights(A1,b1,t);
  assert(read.every((x,i)=>eq(mul(Q(t[i].fac),x),o)),"implicit repaired paid");
  assert(A1.flat().concat(b1).every(x=>inRadix(x,B)),"implicit radix");
  if(common)assert(A1.every((row,i)=>eq(row[i],gamma)),"common diagonal repair");
  assert(A1.length===b.length+libs[p].t.length-1,"implicit merged first");
  implicitChecks+=t.length;
 }
 lines.push((common?"common-diagonal":"variable-diagonal")+" repair p="+p+", radix="+B+": exact paid and merged first on 2 meshes.");
}
lines.push("PASS: "+implicitChecks+" paid implicit repair identities.");
const receipt=["PASS: "+repairs+" finite-radix repairs, "+paidChecks+" exact paid tree conditions; integer shared profile matrices through p=8.",...lines].join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
