"use strict";
// Exact rational certificates for positive sparse ERK, k=5,6,7.
const abs = a => a < 0n ? -a : a;
function gcd(a,b) { a=abs(a); b=abs(b); while (b) [a,b]=[b,a%b]; return a; }
function q(a,b=1n) {
  a=BigInt(a); b=BigInt(b); if (!b) throw Error("zero denominator");
  if (b<0n) {a=-a;b=-b;} const d=gcd(a,b); return [a/d,b/d];
}
const zero=q(0), one=q(1), minus=x=>[-x[0],x[1]];
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>add(a,minus(b)), mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const min=(a,b)=>sub(a,b)[0]<=0n?a:b;
function pow(a,n) {let x=one; while(n--) x=mul(x,a); return x;}
function choose(n,k) {let x=1n;for(let i=1;i<=k;i++) x=x*BigInt(n-i+1)/BigInt(i);return x;}
function assert(x,why) {if(!x) throw Error(why);}
const mono=(i,j,c=one)=>new Map(c[0]?[[i+","+j,c]]:[]);
const constp=c=>mono(0,0,c);
const z=mono(1,0), t=mono(0,1);
function sum2(a,b) {
 const p=new Map(a);
 for(const [k,v] of b){const x=add(p.get(k)||zero,v);if(x[0])p.set(k,x);else p.delete(k);}
 return p;
}
function scale(a,c){return new Map([...a].map(([k,v])=>[k,mul(v,c)]).filter(([k,v])=>v[0]));}
function prod2(a,b) {
 let p=new Map();
 for(const [k,v]of a)for(const [l,w]of b){
   const [i,j]=k.split(",").map(Number), [r,s]=l.split(",").map(Number);
   p=sum2(p,mono(i+r,j+s,mul(v,w)));
 }
 return p;
}
const sum=(...xs)=>xs.reduce(sum2,new Map()), prod=(...xs)=>xs.reduce(prod2,constp(one));
function ppower(a,n){let r=constp(one);while(n--)r=prod2(r,a);return r;}
const sq=a=>ppower(a,2), negp=a=>scale(a,q(-1));
function subst(p,X,Y) {
 return sum(...[...p].map(([k,v])=>{const[i,j]=k.split(",").map(Number);return scale(prod(ppower(X,i),ppower(Y,j)),v);}));
}
const beta=j=>q(j*j,4*(4*j*j-1));

function localBasis(k,end){
 const h=[one],betas=Array.from({length:end+1},(_,n)=>beta(n));
 for(let i=1;i<=end;i++)h.push(mul(h[i-1],betas[i]));
 const unit=j=>Array.from({length:k},(_,i)=>i===j?constp(one):new Map());
 const vec=Array.from({length:k},(_,j)=>unit(j));
 // The polynomial variables here are z and s. The variable t in the
 // polynomial helper represents s, until norms() replaces s² by t.
 for(let n=k-1;n<end;n++){
   const curr=vec[n],prev=vec[n-1],next=Array.from({length:k},()=>new Map());
   for(let j=0;j<k-1;j++){
     next[j+1]=sum2(next[j+1],curr[j]);
     if(j>0)next[j-1]=sum2(next[j-1],scale(curr[j],betas[j]));
   }
   next[k-1]=sum2(next[k-1],prod2(t,curr[k-1]));
   next[k-2]=sum2(next[k-2],prod2(z,curr[k-1]));
   vec.push(next.map((w,j)=>sum2(w,scale(prev[j],minus(betas[n])))));
 }
 function inner(m,n){
   let p=new Map();
   for(let j=0;j<k;j++){
     const term=prod2(vec[m][j],vec[n][j]);
     p=sum2(p,j===k-1?scale(prod2(z,term),h[k-2]):scale(term,h[j]));
   }
   return p;
 }
 function norms(){
   return Array.from({length:end-k+2},(_,l)=>{
     const j=k-1+l,p=scale(inner(j,j),div(one,h[j])),out=new Map();
     for(const [key,c]of p){
       const[a,b]=key.split(",").map(Number);
       assert(b%2===0,"unexpected odd norm power");
       out.set(a+","+b/2,c);
     }
     return out;
   });
 }
 return {h,inner,norms,vec};
}
function evalp(p,Z,T){
 let value=zero;
 for(const[key,c]of p){
   const[i,j]=key.split(",").map(Number);
   value=add(value,mul(c,mul(pow(Z,i),pow(T,j))));
 }
 return value;
}
function bideg(p){
 let m=0,n=0;
 for(const[key]of p){const[i,j]=key.split(",").map(Number);m=Math.max(m,i);n=Math.max(n,j);}
 return [m,n];
}
// Exact determinants by fraction elimination; no rounded pivots.
function matrixDet(cols){
 const n=cols.length, a=Array.from({length:n},(_,i)=>cols.map(c=>c[i]));
 let d=one;
 for(let j=0;j<n;j++){
   let p=j;while(p<n&&!a[p][j][0])p++;
   if(p===n)return zero;
   if(p!==j){[a[p],a[j]]=[a[j],a[p]];d=minus(d);}
   const u=a[j][j];d=mul(d,u);
   for(let i=j+1;i<n;i++){
     const c=div(a[i][j],u);
     for(let l=j+1;l<n;l++) a[i][l]=sub(a[i][l],mul(c,a[j][l]));
     a[i][j]=zero;
   }
 }
 return d;
}
function matSolve(cols,target){
 const det=matrixDet(cols);assert(det[0]!==0n,"singular even vectors");
 return {det,ws:cols.map((_,i)=>div(matrixDet(cols.map((c,j)=>i===j?target:c)),det))};
}
function bernCert(P,Z,T){
 const[m,n]=bideg(P);
 const bern=Array.from({length:m+1},(_,i)=>Array.from({length:n+1},(_,j)=>{
   let c=zero;
   for(let a=0;a<=i;a++)for(let b=0;b<=j;b++){
     const w=q(choose(i,a)*choose(j,b),choose(m,a)*choose(n,b));
     c=add(c,mul(mul(mul(P.get(a+","+b)||zero,pow(Z,a)),pow(T,b)),w));
   }
   return c;
 }));
 function split(a){
   const lo=[],hi=[];
   while(a.length>1){lo.push(a[0]);hi.push(a.at(-1));a=a.slice(1).map((x,i)=>mul(add(x,a[i]),q(1,2)));}
   return [[...lo,a[0]],[a[0],...hi.reverse()]];
 }
 const transpose=b=>b[0].map((_,j)=>b.map(row=>row[j]));
 function split2(b,axis){
   if(axis===0)return split2(transpose(b),1).map(transpose);
   const parts=b.map(split);return [parts.map(x=>x[0]),parts.map(x=>x[1])];
 }
 let leaves=0,maxDepth=0,smallest=null;
 function check(b,depth=0){
   const m=b.flat().reduce(min);
   if(m[0]>0n){leaves++;maxDepth=Math.max(maxDepth,depth);smallest=smallest===null?m:min(smallest,m);return;}
   assert(depth<10,"unproved cell");
   for(const c of split2(b,depth%2))check(c,depth+1);
 }
 check(bern);
 return {leaves,maxDepth,smallest:smallest.join("/")};
}
// Direct moments in the monic basis. This is independent of the squared-norm
// recurrence used for the dual and the even Cramer coordinates.
function directMoments(k,Z,S,end){
 let v=Array(k).fill(zero);v[0]=one;
 const m=[one];
 for(let n=0;n<end;n++){
   const next=Array(k).fill(zero);
   for(let j=0;j<k-1;j++){
     next[j+1]=add(next[j+1],v[j]);
     if(j>0)next[j-1]=add(next[j-1],mul(beta(j),v[j]));
   }
   next[k-1]=add(next[k-1],mul(S,v[k-1]));
   next[k-2]=add(next[k-2],mul(Z,v[k-1]));
   v=next;m.push(v[0]);
 }
 return m;
}
const targetMoment=j=>j%2?zero:q(1n,(2n**BigInt(j))*BigInt(j+1));
const cases=[
 {k:5,N:40,pairs:[[11,33],[9,37],[38,33],[6,6],[35,4]],leaves:45,
  min:"205768802657592743/10105972148142080000",det:"+",odd:"-"},
 {k:6,N:40,pairs:[[7,11],[4,16],[1,16],[32,5],[7,38],[36,21]],leaves:46,
  min:"23903520722740074347/733973388900433920000",det:"+",odd:"+"},
 {k:7,N:80,pairs:[[14,77],[11,43],[74,1],[8,1],[71,1],[9,78],[8,51]],leaves:46,
  min:"24828868542785521811867989/745878349409065886841569280",det:"-",odd:"+"}
];
const sign=x=>x[0]>0n?"+":x[0]<0n?"-":"0";
for(const spec of cases){
 const{k,N,pairs}=spec,{inner,norms}=localBasis(k,2*k-2),R=norms();
 const P=sum(R.at(-1),scale(R[0],q(-1,5)),scale(R[1],q(-1,5)),scale(R[2],q(-3,5)));
 const[m,n]=bideg(P);assert(m===k&&n===k-1,"dual bidegree");
 for(const[Z,T]of [[q(1,8),zero],[zero,q(1,2)]]){
   const p=subst(P,sum(z,constp(Z)),sum(t,constp(T)));
   assert([...p.values()].every(c=>c[0]>=0n),"tail coefficient");
   assert(p.get("0,0")[0]>0n,"tail constant");
 }
 const cert=bernCert(P,q(1,8),q(1,2));
 assert(cert.leaves===spec.leaves&&cert.maxDepth===8&&cert.smallest===spec.min,"Bernstein receipt");
 const a=q(2*(2*k-3),k-1);
 const params=pairs.map(([i,j])=>[div(q(i,2*N),a),q((N-i)*j,2*N*N)]);
 for(const[Z,S]of params){
   assert(Z[0]>0n&&S[0]>0n,"positive parameter");
   assert(sub(q(1,2),add(S,mul(a,Z)))[0]>0n,"Jacobi interior guard");
 }
 const cols=params.map(([Z,S])=>[one,...R.slice(0,k-1).map(p=>evalp(p,Z,mul(S,S)))]);
 const{det,ws}=matSolve(cols,Array(k).fill(one));
 assert(sign(det)===spec.det,"even determinant");
 assert(ws.every(w=>sub(w,q(1,100))[0]>0n),"all barycentric probabilities > 1/100");
 const oddCols=params.map(([Z,S])=>Array.from({length:k-1},(_,j)=>evalp(inner(k-1+j,k+j),Z,S)));
 // The first k-1 pairs already have full odd rank.
 assert(sign(matrixDet(oddCols.slice(0,k-1)))===spec.odd,"odd determinant");
 const end=4*k-5,moms=params.map(([Z,S])=>directMoments(k,Z,S,end));
 const reflected=params.map(([Z,S])=>directMoments(k,Z,minus(S),end));
 let localChecks=0,mixChecks=0;
 for(let l=0;l<k;l++)for(let j=0;j<=end;j++){
   assert(sub(reflected[l][j],j%2?minus(moms[l][j]):moms[l][j])[0]===0n,"reflection");
   if(j<=2*k-3){assert(sub(moms[l][j],targetMoment(j))[0]===0n,"low moment");localChecks++;}
 }
 for(let j=0;j<=end;j++){
   const avg=ws.reduce((a,w,l)=>add(a,mul(w,div(add(moms[l][j],reflected[l][j]),q(2)))),zero);
   assert(sub(avg,targetMoment(j))[0]===0n,"direct mixture moment");mixChecks++;
 }
 const receipt="k="+k+": PASS, dual bidegree ("+m+","+n+"), "+cert.leaves+
 " Bernstein leaves, depth "+cert.maxDepth+", min "+cert.smallest+
 "; both positive tails; "+localChecks+" low and "+mixChecks+
 " averaged moment checks; all probabilities >1/100; full even and odd rank.";
 if(typeof text==="function")text(receipt);else console.log(receipt);
}
