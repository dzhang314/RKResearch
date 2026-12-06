"use strict";
// Exact positive sparse ERK row-cap certificates, k=8,...,12.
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


const var3=i=>{const p=[0,0,0];p[i]=1;return new Map([[p.join(","),one]])};
const Z3=var3(0),A3=var3(1),S3=var3(2);
const C3=c=>new Map(c[0]?[["0,0,0",c]]:[]);
function mul3(a,b){
 let p=new Map();for(const[k,v]of a)for(const[l,w]of b){
   const ex=k.split(",").map(Number),ey=l.split(",").map(Number);
   const key=ex.map((x,i)=>x+ey[i]).join(","),c=add(p.get(key)||zero,mul(v,w));
   if(c[0])p.set(key,c);else p.delete(key);
 }return p;
}
function pow3(a,n){let p=C3(one);while(n--)p=mul3(p,a);return p}
const sum3=(...x)=>x.reduce(sum2,new Map()),prod3=(...x)=>x.reduce(mul3,C3(one));
function subst3(p,vs){
 return sum3(...[...p].map(([key,c])=>scale(prod3(...key.split(",").map((x,i)=>pow3(vs[i],Number(x)))),c)));
}
function local3Basis(k,end){
 const h=[one],betas=Array.from({length:end+1},(_,n)=>beta(n));
 for(let i=1;i<=end;i++)h.push(mul(h[i-1],betas[i]));
 const unit=j=>Array.from({length:k},(_,i)=>i===j?C3(one):new Map());
 const vec=Array.from({length:k-1},(_,j)=>unit(j));
 for(let n=k-2;n<end;n++){
   const curr=vec[n],prev=vec[n-1],next=Array.from({length:k},()=>new Map());
   for(let j=0;j<k-1;j++){
      next[j+1]=sum2(next[j+1],curr[j]);
      if(j>0)next[j-1]=sum2(next[j-1],scale(curr[j],betas[j]));
   }
   next[k-2]=sum3(next[k-2],mul3(A3,curr[k-2]),mul3(Z3,curr[k-1]));
   next[k-1]=sum2(next[k-1],mul3(S3,curr[k-1]));
   vec.push(next.map((w,j)=>sum2(w,scale(prev[j],minus(betas[n])))));
 }
 function inner(m,n){
   let p=new Map();
   for(let j=0;j<k;j++){
     const term=mul3(vec[m][j],vec[n][j]);
     p=sum2(p,j===k-1?scale(mul3(Z3,term),h[k-2]):scale(term,h[j]));
   }
   return p;
 }
 const norms=Array.from({length:end-k+2},(_,l)=>{let j=k-1+l;return scale(inner(j,j),div(one,h[j]))});
 return {norms,inner,h,vec};
}
function dual3(k=8,ws=[q(84,1000),q(35,1000),q(159,1000),q(284,1000),q(275,1000),q(275,1000)]){
 const {norms}=local3Basis(k,2*k-3),c=sub(ws.reduce(add,zero),one);
 return sum3(norms.at(-1),...ws.map((w,i)=>scale(norms[i],minus(w))),C3(c));
}
function degree3(p){let d=[0,0,0];for(const[key]of p)key.split(",").map(Number).forEach((x,i)=>d[i]=Math.max(d[i],x));return d}
function eval3(p,vs){let s=zero;for(const[key,c]of p)s=add(s,mul(c,key.split(",").map(Number).reduce((r,i,j)=>mul(r,pow(vs[j],i)),one)));return s}

function bernAxis(p,axis,L,R){
 const v=[Z3,A3,S3];v[axis]=sum2(C3(L),scale(v[axis],sub(R,L)));
 const shifted=subst3(p,v),deg=degree3(shifted)[axis],out=new Map();
 for(const[k,c]of shifted){
   let powers=k.split(",").map(Number),n=powers[axis];
   for(let i=n;i<=deg;i++){
      powers[axis]=i;let key=powers.join(","),z=add(out.get(key)||zero,mul(c,q(choose(i,n),choose(deg,n))));
      if(z[0])out.set(key,z);else out.delete(key);
   }
 }
 return out;
}

function tensorCertificate(poly,bounds,strictAxes=[],maxDepth=30){
 // bounds entries null mean unbounded positive power coordinate, otherwise [lower,upper] for Bernstein.
 // Shift unbounded axes before calling. Strict axes = unbounded axes: their power index must all be zero for strict positivity.
 let p=poly;
 for(let ax=0;ax<3;ax++)if(bounds[ax])p=bernAxis(p,ax,bounds[ax][0],bounds[ax][1]);
 const dim=degree3(poly).map(d=>d+1);
 // degree3 of shifted Bernstein coefficients might shrink occasionally; preserve intended dimensions from p.
 const d=degree3(p).map((x,i)=>Math.max(x+1,dim[i]));
 const strides=[d[1]*d[2],d[2],1],size=d[0]*d[1]*d[2],arr=Array(size).fill(0n);
 let den=1n;
 for(const c of p.values())den=den/gcd(den,c[1])*c[1];
 for(const[key,c]of p){let idx=key.split(",").map(Number).reduce((s,x,i)=>s+x*strides[i],0);arr[idx]=c[0]*(den/c[1]);}
 const strictIdx=new Uint8Array(size);
 for(let i=0;i<d[0];i++)for(let j=0;j<d[1];j++)for(let l=0;l<d[2];l++){
   let x=[i,j,l],idx=i*strides[0]+j*strides[1]+l;
   if(strictAxes.every(a=>x[a]===0))strictIdx[idx]=1;
 }
 const axes=[0,1,2].filter(i=>bounds[i]);
 function split(a,ax){
   let n=d[ax]-1,st=strides[ax],lo=Array(size).fill(0n),hi=Array(size).fill(0n);
   // Enumerate each tensor row starts at coordinate ax=0.
   for(let idx=0;idx<size;idx++)if(Math.floor(idx/st)%d[ax]===0){
     let b=Array.from({length:n+1},(_,i)=>a[idx+i*st]);
     for(let r=0;r<=n;r++){
       const f=1n<<BigInt(n-r);
       lo[idx+r*st]=b[0]*f;hi[idx+(n-r)*st]=b.at(-1)*f;
       if(r<n)b=b.slice(1).map((x,i)=>x+b[i]);
     }
   }
   return [lo,hi];
 }
 let leaves=0,depthMax=0,visited=0;
 function check(a,dep){
   visited++;
   let ok=true;
   for(let i=0;i<size;i++)if(a[i]<0n||(strictIdx[i]&&a[i]===0n)){ok=false;break;}
   if(ok){leaves++;depthMax=Math.max(depthMax,dep);return;}
   if(dep>=maxDepth)throw Error("depth fail "+dep+" leaves "+leaves+" visited "+visited);
   assert(axes.length>0,"unproved unbounded tail");const ax=axes[dep%axes.length];for(const b of split(a,ax))check(b,dep+1);
 }
 check(arr,0);
 return {dim:d,leaves,depthMax,visited};
}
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
const targetMoment=j=>j%2?zero:q(1n,(2n**BigInt(j))*BigInt(j+1));
function threeMoments(k,Z,A,S,end){
 let v=Array(k).fill(zero);v[0]=one;let m=[one];
 for(let n=0;n<end;n++){
  const next=Array(k).fill(zero);
  for(let j=0;j<k-1;j++){next[j+1]=add(next[j+1],v[j]);if(j>0)next[j-1]=add(next[j-1],mul(beta(j),v[j]));}
  next[k-2]=add(next[k-2],mul(A,v[k-2]));
  next[k-2]=add(next[k-2],mul(Z,v[k-1]));
  next[k-1]=add(next[k-1],mul(S,v[k-1]));
  v=next;m.push(v[0]);
 }
 return m;
}
const specs=[
 [8,[[0,-23,1],[0,0,21],[11,15,23],[15,21,22],[1,0,3],[9,-12,9],[15,12,15]]],
 [9,[[0,-23,1],[0,0,21],[10,16,23],[16,-3,22],[17,22,21],[3,6,3],[7,21,18],[10,15,7]]],
 [10,[[0,0,21],[10,16,22],[16,22,20],[11,17,7],[20,-1,20],[1,10,3],[4,-4,23],[17,18,17],[19,9,15]]],
 [11,[[0,0,22],[14,22,21],[8,-18,9],[6,-5,2],[20,-12,20],[18,19,18],[19,12,16],[20,4,18],[18,-19,23],[4,-12,4]]],
 [12,[[0,0,22],[2,-14,4],[19,23,20],[0,0,1],[4,20,7],[20,7,16],[20,14,18],[19,20,18],[17,-18,23],[10,-8,3],[20,-14,17]]]
];

const receipts=[];
const compactCounts=[[4782,25],[5477,28],[6532,28],[7281,28],[7985,28]];
for(let k=8;k<=12;k++){
 const P=dual3(k);
 assert(degree3(P).join(",")===[k-1,2*k-2,2*k-4].join(","),"dual tridegree");
 const tests=[
  ["a>=1, s>=0",subst3(P,[Z3,sum2(A3,C3(one)),S3]),[null,null,null],[0,1,2],1,0],
  ["a>=1, -1/2<=s<=0",subst3(P,[Z3,sum2(A3,C3(one)),scale(S3,q(-1))]),[null,null,[zero,q(1,2)]],[0,1],1,0],
  ["s>=1, -1/2<=a<=1",subst3(P,[Z3,A3,sum2(S3,C3(one))]),[null,[q(-1,2),one],null],[0,2],4,3],
  ["z>=2, bounded a,s",subst3(P,[sum2(Z3,C3(q(2))),A3,S3]),[null,[q(-1,2),one],[q(-1,2),one]],[0],1,0],
  ["0<=z<=2, bounded a,s",P,[[zero,q(2)],[q(-1,2),one],[q(-1,2),one]],[],...compactCounts[k-8]]
 ];
 for(const[name,p,bounds,strict,expectedLeaves,expectedDepth]of tests){
  const r=tensorCertificate(p,bounds,strict,29);
  assert(r.leaves===expectedLeaves&&r.depthMax===expectedDepth,"certificate shape "+name);
 }
 receipts.push("Upper k="+k+": all four tails certified (1,1,4,1 cells); "+compactCounts[k-8][0]+
  " compact cells, depth "+compactCounts[k-8][1]+".");
}
const sign=x=>x[0]>0n?"+":x[0]<0n?"-":"0";
const signs=[["+","-"],["-","-"],["-","+"],["+","-"],["-","-"]];
for(let idx=0;idx<specs.length;idx++){
 const[k,triples]=specs[idx],N=24,aK=q(2*(2*k-3),k-1);
 const params=triples.map(([i,j,l],ix)=>{
   const u=q(i,N),v=(i===0&&j===0)?q(ix+1,100*N):q(j,N),w=q(l,N);
   const A=div(u,aK),S=div(v,q(2)),UV=mul(u,v),UPV=add(u,v);
   const top=add(one,sub(UV,q(abs(UPV[0]),UPV[1])));
   const Z=div(mul(w,top),mul(q(2),aK));
   assert(Z[0]>0n,"positive z");
   for(const e of [-1,1]){
     const eQ=q(e),d=add(div(one,aK),mul(eQ,A)),diag=add(q(1,2),mul(eQ,S));
     assert(d[0]>0n&&diag[0]>0n&&sub(mul(d,diag),Z)[0]>0n,"Schur guard");
   }
   return [Z,A,S];
 });
 const end=4*k-7,M=params.map(([Z,A,S])=>threeMoments(k,Z,A,S,end));
 const refl=params.map(([Z,A,S])=>threeMoments(k,Z,minus(A),minus(S),end));
 let lowChecks=0;
 for(let l=0;l<params.length;l++)for(let j=0;j<=end;j++){
   assert(sub(refl[l][j],j%2?minus(M[l][j]):M[l][j])[0]===0n,"reflection");
   if(j<=2*k-4){assert(sub(M[l][j],targetMoment(j))[0]===0n,"low moment");lowChecks++;}
 }
 const evenDegrees=Array.from({length:k-2},(_,l)=>2*k-2+2*l);
 const cols=M.map(m=>[one,...evenDegrees.map(j=>div(m[j],targetMoment(j)))]);
 const{det,ws}=matSolve(cols,Array(k-1).fill(one));
 assert(sign(det)===signs[idx][0],"even rank");
 assert(ws.every(w=>sub(w,q(1,1000))[0]>0n),"probabilities >1/1000");
 const oddDegrees=Array.from({length:k-1},(_,l)=>2*k-3+2*l);
 assert(sign(matrixDet(M.map(m=>oddDegrees.map(j=>m[j]))))===signs[idx][1],"odd rank");
 for(let j=0;j<=end;j++){
   const a=ws.reduce((v,w,l)=>add(v,mul(w,div(add(M[l][j],refl[l][j]),q(2)))),zero);
   assert(sub(a,targetMoment(j))[0]===0n,"averaged moment");
 }
 receipts.push("Lower k="+k+": order "+(4*k-5)+", "+lowChecks+" low + "+(end+1)+
   " averaged exact moments; Schur guards; all probabilities >1/1000; full even/odd rank.");
}
const receipt=receipts.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
