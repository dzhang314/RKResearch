"use strict";
const abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("division");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const z=Q(0),o=Q(1),half=Q(1,2),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const aq=a=>Q(abs(a[0]),a[1]),lt=(a,b)=>sub(a,b)[0]<0n,eq=(a,b)=>sub(a,b)[0]===0n,max=(a,b)=>lt(a,b)?b:a;
function pow(a,k){let b=o;for(let i=0;i<k;i++)b=mul(a,b);return b}
const assert=(p,m)=>{if(!p)throw Error(m)};
const sum=v=>v.reduce(add,z),dot=(a,b)=>sum(a.map((x,j)=>mul(x,b[j]))),had=(a,b)=>a.map((x,i)=>mul(x,b[i]));
const p2=k=>k>=0?Q(1n<<BigInt(k)):Q(1n,1n<<BigInt(-k));
function RNE(x,q){
 if(!x[0])return z;
 let a=aq(x),e=a[0].toString(2).length-a[1].toString(2).length;
 while(lt(a,p2(e)))e--;
 while(!lt(a,p2(e+1)))e++;
 let h=p2(e-q+1),y=div(a,h),n=y[0]/y[1],r=y[0]%y[1];
 if(2n*r>y[1]||(2n*r===y[1]&&n%2n))n++;
 return mul(Q(x[0]<0n?-n:n),h);
}
function table(m){
 let a=[[z,z,z,z,z],[half,z,z,z,z],[Q(6n,m),sub(half,Q(6n,m)),z,z,z],[z,Q(-12n,m-12n),Q(m,m-12n),z,z],[sub(half,Q(2n*m*m)),Q(2n*m*m),z,z,z]];
 let b=[Q(1,6),sub(Q(1,3),Q(1,m*m*m)),Q(1,3),Q(1,6),Q(1,m*m*m)];
 return [a,b];
}
const av=(A,v)=>A.map(a=>dot(a,v));
const fs=[1,2,3,6,4,8,12,24];
function weights([A,b]){
 let c=av(A,[o,o,o,o,o]),d=av(A,c),c2=had(c,c),vec=[[o,o,o,o,o],c,c2,d,had(c2,c),had(c,d),av(A,c2),av(A,d)];
 return vec.map(v=>dot(b,v));
}
function residuals(T){return weights(T).map((a,i)=>sub(mul(Q(fs[i]),a),o))}
function step([A,b],dim,nonlinear,r){
 let K=[];
 function combine(v){
 let out=Array(dim).fill(z);
 for(let j=0;j<v.length;j++)if(v[j][0]){
   assert(j<K.length,"explicit stage");
   for(let i=0;i<dim;i++)out[i]=r(add(out[i],r(mul(v[j],K[j][i]))));
 }
 return out;
 }
 for(let a of A){
   let Y=combine(a);
   K.push(nonlinear?[o,Y[0],r(mul(Y[0],Y[1]))]:[o,...Y.slice(0,-1)]);
 }
 return combine(b);
}
const eMixed=[o,half,Q(1,8)],eChain=[o,half,Q(1,6),Q(1,24)],identity=x=>x;
function normInf(a,b){return a.map((x,i)=>aq(sub(x,b[i]))).reduce(max,z)}
const fmt=x=>x.join("/");
const fl=x=>Number(x[0])/Number(x[1]);
const selected=new Set([5,8,12,16,26,56,100,128]);
let receipts=[],maxAsym=z,maxArith=z,maxLinear=z;
for(let k=5;k<=128;k++){
 let m=1n<<BigInt(k),q=2*k+1,u=p2(-q),T=table(m),round=x=>RNE(x,q),V=[T[0].map(row=>row.map(round)),T[1].map(round)],rr=residuals(V);
 assert(residuals(T).every(x=>!x[0]),"exact order4 "+k);
 assert(eq(V[0][4][0],Q(-2n*m*m))&&eq(V[0][4][1],Q(2n*m*m))&&eq(V[1][4],Q(1,m*m*m)),"last row tie "+k);
 for(let [i,j]of [[1,0],[2,0],[2,1]])assert(eq(V[0][i][j],T[0][i][j]),"head dyadic");
 let b13=sub(Q(1,6),Q(1,24n*m*m)),b23=sub(Q(1,3),Q(1,12n*m*m));
 assert(eq(V[1][0],b13)&&eq(V[1][3],b13)&&eq(V[1][1],b23)&&eq(V[1][2],b23),"b rounding "+k);
 if(k>=12)assert(eq(V[0][3][2],sum([o,Q(12n,m),Q(144n,m*m)])),"a43 exact rounded grid "+k);
 assert(eq(rr[0],add(neg(Q(1,4n*m*m)),Q(1,m*m*m))),"consistency");
 for(let i=0;i<8;i++){
   let x=mul(Q(m*m*m),add(rr[i],add(mul(u,half),i===5?Q(4n,m):z)));
   if(k>=12){maxAsym=max(maxAsym,aq(x));assert(lt(aq(x),Q(100000)),"uniform replay remainder "+k+" "+i)}
 }
 let exN=step(T,3,true,identity),exL=step(T,4,false,identity);
 assert(normInf(exN,eMixed)[0]===0n&&normInf(exL,eChain)[0]===0n,"exact calibration "+k);
 let cN=step(V,3,true,identity),cL=step(V,4,false,identity),nN=step(V,3,true,round),nL=step(V,4,false,round);
 assert(eq(sub(cN[2],eMixed[2]),div(rr[5],Q(8))),"tree isolation");
 let aN=div(normInf(nN,cN),u),aL=div(normInf(nL,cL),u),tL=div(normInf(nL,eChain),u);
 maxArith=max(maxArith,max(aN,aL));maxLinear=max(maxLinear,tL);
 assert(lt(aN,Q(32))&&lt(aL,Q(32))&&lt(tL,Q(32)),"native replay bounded "+k);
 if(selected.has(k))receipts.push({k,q,m:String(m),normalizedChainResidualsOverU:[0,1,3,7].map(i=>fl(div(rr[i],u))),mixedResidualOverU:fl(div(rr[5],u)),
   mixedNativeThirdError:fl(sub(nN[2],eMixed[2])),mixedNativeThirdTimes2m:fl(mul(Q(2n*m),sub(nN[2],eMixed[2]))),
   nonlinearArithmeticInfOverU:fl(aN),linearTotalInfOverU:fl(tL),
   exactNativeMixedFinal:nN.map(fmt),exactNativeLinearFinal:nL.map(fmt)});
}
// Independent exact rounding tie checks at two binade boundaries.
for(let q of [3,11,53]){
 assert(eq(RNE(sub(p2(q),half),q),p2(q)),"upper even tie");
 assert(eq(RNE(neg(sub(p2(q),half)),q),neg(p2(q))),"negative tie");
 assert(eq(RNE(add(o,p2(-q)),q),o),"lower even tie");
}
let result={tests:124,asymptoticReplays:117,maxScaledAsymptoticRemainder:fl(maxAsym),maxArithmeticOverU:fl(maxArith),maxLinearTotalOverU:fl(maxLinear),receipts};
let out=JSON.stringify(result);
if(typeof text==="function")text(out);else console.log(out);
