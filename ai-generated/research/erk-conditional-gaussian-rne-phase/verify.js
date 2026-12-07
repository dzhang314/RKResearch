"use strict";
const z=[0n,1n],o=[1n,1n],abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],aq=a=>[abs(a[0]),a[1]],assert=(s,m)=>{if(!s)throw Error(m)};
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),fmt=a=>a[0]+"/"+a[1],pow=(a,k)=>{let x=o;while(k--)x=mul(x,a);return x};
const cols=(A,F)=>A.map(row=>F.map(i=>row[i])),transpose=A=>A[0].map((_,i)=>A.map(row=>row[i]));
function trees(K){
 let t=[{n:1,cs:[],fac:1n,key:"()",chain:true,label:"leaf"}];
 for(let n=2;n<=K;n++){
  let upto=t.length,cs=[];
  function visit(rem,i){
   if(!rem){let fac=BigInt(n);for(let j of cs)fac*=t[j].fac;const key="("+cs.map(j=>t[j].key).join("")+")";t.push({n,cs:cs.slice(),fac,key,chain:cs.length===1&&t[cs[0]].chain});return;}
   for(let j=i;j<upto&&t[j].n<=rem;j++){cs.push(j);visit(rem-t[j].n,j);cs.pop();}
  }visit(n-1,0);
 }return t;
}
const D=(x,d=z)=>({x,d}),DA=(a,b)=>D(add(a.x,b.x),add(a.d,b.d)),DM=(a,b)=>D(mul(a.x,b.x),add(mul(a.d,b.x),mul(a.x,b.d)));
function gradient(A,b,ts){
 const s=b.length,vars=[];
 for(let i=0;i<s;i++)if(b[i][0])vars.push(["b",i]);
 for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(A[i][j][0])vars.push(["a",i,j]);
 const J=ts.map(()=>[]);
 for(let v of vars){
  let B=b.map((x,i)=>D(x,v[0]==="b"&&v[1]===i?x:z)),AA=A.map((row,i)=>row.map((x,j)=>D(x,v[0]==="a"&&v[1]===i&&v[2]===j?x:z)));
  const phi=[];
  for(let t of ts){
   const p=Array(s).fill(D(o));
   for(let k of t.cs){
    for(let i=0;i<s;i++){let a=D(z);for(let j=0;j<i;j++)if(AA[i][j].x[0]||AA[i][j].d[0])a=DA(a,DM(AA[i][j],phi[k][j]));p[i]=DM(p[i],a);}
   }
   phi.push(p);let w=D(z);for(let i=0;i<s;i++)w=DA(w,DM(B[i],p[i]));J[phi.length-1].push(mul(Q(t.fac),w.d));
  }
 }
 return {J,vars};
}
function independent(C){
 let R=[],basis=[],piv=[];
 for(let raw of C){
  let row=raw.slice();
  for(let k=0;k<basis.length;k++){let a=row[piv[k]];if(a[0])row=row.map((x,i)=>sub(x,mul(a,basis[k][i])));}
  let j=row.findIndex(x=>x[0]);if(j<0)continue;
  let a=row[j];basis.push(row.map(x=>div(x,a)));piv.push(j);R.push(raw);
 }return R;
}
function inverse(A){
 let n=A.length,B=A.map((row,i)=>row.concat(Array.from({length:n},(_,j)=>i===j?o:z)));
 for(let i=0;i<n;i++){
  let j=i;while(j<n&&!B[j][i][0])j++;if(j===n)return null;
  [B[i],B[j]]=[B[j],B[i]];let a=B[i][i];B[i]=B[i].map(x=>div(x,a));
  for(let k=0;k<n;k++)if(k!==i){let a=B[k][i];if(a[0])B[k]=B[k].map((x,j)=>sub(x,mul(a,B[i][j])));}
 }return B.map(r=>r.slice(n));
}
const method=(name,A,b,p)=>({name,A:A.map(row=>row.map(x=>Array.isArray(x)?Q(...x):Q(x))),b:b.map(x=>Array.isArray(x)?Q(...x):Q(x)),p});
const methods=[
 method("midpoint",[[0,0],[[1,2],0]],[0,1],2),
 method("Ralston2",[[0,0],[[2,3],0]],[[1,4],[3,4]],2),
 method("Heun2",[[0,0],[1,0]],[[1,2],[1,2]],2),
 method("Heun3",[[0,0,0],[[1,3],0,0],[0,[2,3],0]],[[1,4],0,[3,4]],3),
 method("SSPRK3",[[0,0,0],[1,0,0],[[1,4],[1,4],0]],[[1,6],[1,6],[2,3]],3),
 method("classicalRK4",[[0,0,0,0],[[1,2],0,0,0],[0,[1,2],0,0],[0,0,1,0]],[[1,6],[1,3],[1,3],[1,6]],4),
 method("3/8 rule",[[0,0,0,0],[[1,3],0,0,0],[[-1,3],1,0,0],[1,-1,1,0]],[[1,8],[3,8],[3,8],[1,8]],4)
];

const p2=k=>k>=0?Q(1n<<BigInt(k)):Q(1n,1n<<BigInt(-k));
function rne(x,q){
 if(!x[0])return z;
 const a=aq(x);let e=a[0].toString(2).length-a[1].toString(2).length;
 while(lt(a,p2(e)))e--;while(!lt(a,p2(e+1)))e++;
 const h=p2(e-q+1),v=div(a,h);let k=v[0]/v[1],rem=v[0]%v[1];
 if(2n*rem>v[1]||(2n*rem===v[1]&&k%2n))k++;
 return mul(Q(x[0]<0n?-k:k),h);
}
function binade(a){a=aq(a);let e=a[0].toString(2).length-a[1].toString(2).length;while(lt(a,p2(e)))e--;while(!lt(a,p2(e+1)))e++;return e;}
function oddpart(d){while(d%2n===0n)d/=2n;return d;}
function period(x){const d=oddpart(x[1]);if(d===1n)return 1;let k=1,v=2n%d;while(v!==1n){v=v*2n%d;k++;if(k>100000)throw Error("period");}return k;}
const lcm=(a,b)=>Number(BigInt(a)*BigInt(b)/gcd(BigInt(a),BigInt(b)));
function proj(C0,g){
 const C=independent(C0),G=C.map(row=>C.map(other=>dot(row,other))),I=inverse(G);
 if(!C.length)return {C,lambda:[],h:g,E2:dot(g,g)};
 const v=C.map(row=>dot(row,g)),lambda=I.map(row=>dot(row,v)),h=g.map((x,i)=>sub(x,dot(lambda,C.map(row=>row[i]))));
 assert(C.every(row=>eq(dot(row,h),z)),"projection");
 return {C,lambda,h,E2:dot(h,h)};
}
function normalizedWeights(A,b,ts){
 const s=b.length,phi=[];
 for(let t of ts){
  let p=Array(s).fill(o);
  for(let k of t.cs)for(let i=0;i<s;i++)p[i]=mul(p[i],dot(A[i],phi[k]));
  phi.push(p);
 }
 return phi.map((v,i)=>mul(Q(ts[i].fac),dot(b,v)));
}
function analyze(m,targetFn,weighted=false){
 const ts=trees(m.p+1),{J,vars}=gradient(m.A,m.b,ts);
 const amounts=vars.map(v=>v[0]==="b"?m.b[v[1]]:m.A[v[1]][v[2]]),P=amounts.reduce((k,x)=>lcm(k,period(x)),1);
 const amp=amounts.map(x=>!weighted?o:oddpart(x[1])===1n?z:div(p2(binade(x)),aq(x)));
 const scaled=J.map(row=>row.map((v,i)=>mul(v,amp[i])));
 const Cidx=ts.map((t,i)=>[t,i]).filter(([t])=>t.chain&&t.n<=m.b.length).map(([_,i])=>i);
 // Preserve the correspondence between independent rows and tree indices.
 let ci=[],C=[];
 for(let i of Cidx){const R=independent(C.concat([scaled[i]]));if(R.length>C.length){ci.push(i);C.push(scaled[i]);}}
 const orig=normalizedWeights(m.A,m.b,ts),targets=ts.map((t,i)=>[t,i]).filter(([t])=>targetFn(t));
 const data=targets.map(([t,i])=>({t,i,...proj(C,scaled[i]),ys:[],finite:[],maxRemainder:z}));
 const q0=32;
 for(let x of amounts){let d=x[1],a=0;while(d%2n===0n){a++;d/=2n;}assert(q0-binade(x)-1-a>=0,"phase preperiod threshold");}
 for(let q=q0;q<q0+P;q++){
  const u=p2(-q),dq=amounts.map(x=>div(sub(rne(x,q),x),mul(u,x)));
  const dqp=amounts.map(x=>div(sub(rne(x,q+P),x),mul(p2(-q-P),x)));
  assert(dq.every((x,i)=>eq(x,dqp[i])),"full period");
  const noise=dq.map((v,i)=>{if(!amp[i][0]){assert(!v[0],"exact coefficient");return z;}let w=div(v,amp[i]);assert(!lt(o,aq(w)),"half ulp amplitude");return w;});
  const A=m.A.map(row=>row.map(x=>rne(x,q))),b=m.b.map(x=>rne(x,q)),w=normalizedWeights(A,b,ts);
  const dw=w.map((x,i)=>sub(x,orig[i]));
  if(m.name==="SSPRK3"||m.name==="classicalRK4")assert(ts.every((t,i)=>t.n>m.p||eq(dw[i],dw[0])),"all paid shape differences vanish");
  for(let a of data){
   const y=dot(a.h,noise),f=div(sub(dw[a.i],dot(a.lambda,ci.map(i=>dw[i]))),u),err=div(aq(sub(f,y)),u);
   a.ys.push(y);a.finite.push(f);if(lt(a.maxRemainder,err))a.maxRemainder=err;
  }
 }
 return data.map(a=>({method:m.name,target:a.t.key,period:P,E2:a.E2,R2:div(sum(a.ys.map(x=>mul(x,x))),Q(P)),mean:div(sum(a.ys),Q(P)),maxRemainder:a.maxRemainder,phases:a.ys}));
}
const grid=[];
for(let d=2;d<=14;d++)for(let n=Math.ceil(d/2);n<=d;n++){
 if(gcd(BigInt(n),BigInt(d))!==1n)continue;
 const x=Q(n,d),b2=div(o,mul(Q(2),x)),b1=sub(o,b2);
 const m={name:"x="+fmt(x),A:[[z,z],[x,z]],b:[b1,b2],p:2};
 const a=analyze(m,t=>t.n===3&&!t.chain)[0];
 a.x=x;const r=sub(mul(Q(2),x),o);let expected=z;if(r[0])expected=div(pow(mul(Q(3,2),x),2),add(pow(div(o,r),2),Q(2)));assert(eq(a.E2,expected),"p2 exact conditional Euclidean energy");a.LP=mul(mul(Q(3,2),x),lt(o,aq(sub(mul(Q(2),x),o)))?o:aq(sub(mul(Q(2),x),o)));
 a.weighted=analyze(m,t=>t.n===3&&!t.chain,true)[0];grid.push(a);
}
let conc=0,disc=0,tie=0,concNZ=0,discNZ=0,tieNZ=0;
function sign(a,b){return lt(a,b)?-1:lt(b,a)?1:0;}
let reversal=null,best=z;
for(let i=0;i<grid.length;i++)for(let j=0;j<i;j++){
 const a=grid[i],b=grid[j],s=sign(a.E2,b.E2)*sign(a.R2,b.R2);
 if(s>0)conc++;else if(s<0)disc++;else tie++;
 if(a.R2[0]&&b.R2[0]){
  if(s>0)concNZ++;else if(s<0)discNZ++;else tieNZ++;
  if(s<0){const hi=lt(a.E2,b.E2)?b:a,lo=hi===a?b:a,ratio=mul(div(hi.E2,lo.E2),div(lo.R2,hi.R2));if(lt(best,ratio)){best=ratio;reversal=[hi,lo];}}
 }
}
const controls=[],weightedControls=[];
for(let m of methods){
 let pred=m.p===2?t=>t.n===3&&!t.chain:t=>t.n<=m.p&&!t.chain;
 controls.push(...analyze(m,pred));weightedControls.push(...analyze(m,pred,true));
}
let wc=0,wd=0,wt=0,wcn=0,wdn=0,wtn=0,wrev=null,wbest=z;
for(let i=0;i<grid.length;i++)for(let j=0;j<i;j++){const a=grid[i].weighted,b=grid[j].weighted,s=sign(a.E2,b.E2)*sign(a.R2,b.R2);if(s>0)wc++;else if(s<0)wd++;else wt++;if(a.E2[0]&&b.E2[0]&&a.R2[0]&&b.R2[0]){if(s>0)wcn++;else if(s<0)wdn++;else wtn++;if(s<0){const hi=lt(a.E2,b.E2)?b:a,lo=hi===a?b:a,ratio=mul(div(hi.E2,lo.E2),div(lo.R2,hi.R2));if(lt(wbest,ratio)){wbest=ratio;wrev=[hi,lo];}}}}
const meanSqRows=grid.filter(a=>a.E2[0]).map(a=>({x:fmt(a.x),period:a.period,E2:fmt(a.E2),R2:fmt(a.R2),ratio:fmt(div(mul(Q(6),a.R2),a.E2)),LP:fmt(a.LP),weightedE2:fmt(a.weighted.E2),weightedR2:fmt(a.weighted.R2)}));
const fl=x=>Number(x[0])/Number(x[1]),summary={gridCount:grid.length,conc,disc,tie,nonzero:{conc:concNZ,disc:discNZ,tie:tieNZ},nonzeroResiduals:grid.filter(a=>a.R2[0]).length,selectedReversal:reversal&&reversal.map(a=>({x:fmt(a.x),E2:fmt(a.E2),R2:fmt(a.R2),LP:fmt(a.LP),period:a.period,mean:fmt(a.mean)})),controls:controls.map(a=>({method:a.method,target:a.target,period:a.period,E2:fmt(a.E2),R2:fmt(a.R2),ratio:a.E2[0]?fmt(div(mul(Q(6),a.R2),a.E2)):null,mean:fmt(a.mean),maxFiniteDifferenceOverU:fmt(a.maxRemainder)})),grid:meanSqRows};
summary.weighted={nonzeroEnergy:grid.filter(a=>a.weighted.E2[0]).length,nonzeroResidual:grid.filter(a=>a.weighted.R2[0]).length,conc:wc,disc:wd,tie:wt,nonzero:{conc:wcn,disc:wdn,tie:wtn},reversal:wrev&&wrev.map(a=>({method:a.method,E2:fmt(a.E2),R2:fmt(a.R2),period:a.period})),controls:weightedControls.map(a=>({method:a.method,target:a.target,E2:fmt(a.E2),R2:fmt(a.R2)}))};
const receipt=JSON.stringify(summary);
if(typeof text==="function")text(receipt);else console.log(receipt);
