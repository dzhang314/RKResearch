
"use strict";
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("division by zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
const zero=q(0),one=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const aq=a=>q(abs(a[0]),a[1]),sq=a=>mul(a,a),gt=(a,b)=>sub(a,b)[0]>0n,ge=(a,b)=>sub(a,b)[0]>=0n,minq=(a,b)=>gt(a,b)?b:a,maxq=(a,b)=>gt(a,b)?a:b;
const assert=(v,m)=>{if(!v)throw Error(m)};
function choose(n,k){if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
function leg(j){return Array.from({length:j+1},(_,r)=>(j-r)%2?-choose(j,r)*choose(j+r,r):choose(j,r)*choose(j+r,r))}
function pm(a,b){let c=Array(a.length+b.length-1).fill(0n);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c}
function W(a){return a.reduce((s,x,i)=>i?add(s,q(abs(x),BigInt(i+1))):s,zero)}
function beta(j){return q(j*j,4*(4*j*j-1))}
function us(n){return q(1,n+1)}
function headConst(l){
 const r=Math.floor(l/2),d=Math.floor((l-1)/2),ps=Array.from({length:r+1},(_,j)=>leg(j));let B=zero;
 for(let i=0;i<=r;i++)for(let j=0;j<=r;j++)
   B=add(B,mul(q((2*i+1)*(2*j+1)),sq(W(pm(ps[i],ps[j])))));
 for(let i=0;i<=d;i++)for(let j=0;j<=d;j++)
   B=add(B,mul(q((2*i+1)*(2*j+1)),sq(mul(q(1,2),W(pm(pm(ps[i],ps[j]),[-1n,2n]))))));
 return B;
}
function dualPoly(high,lower){
 let ps=Array.from({length:high+1},(_,i)=>leg(i)),F=Array(2*high+1).fill(zero),a=pm(ps[high],ps[high]),c=neg(one),B=zero;
 for(let i=0;i<a.length;i++)F[i]=add(F[i],q(BigInt(2*high+1)*a[i]));
 for(const[j,w]of lower){
   let b=pm(ps[j],ps[j]);for(let i=0;i<b.length;i++)F[i]=sub(F[i],mul(w,q(BigInt(2*j+1)*b[i])));
   c=add(c,w);B=add(B,mul(w,q(2*j+1)));
 }
 F[0]=add(F[0],c);
 assert(!F.reduce((s,x,i)=>add(s,div(x,q(i+1))),zero)[0],"nonzero uniform dual mean");
 const C0=F.reduce((s,x,i)=>i?add(s,div(aq(x),q(i+1))):s,zero);
 const C1=F.reduce((s,x,i)=>i?add(s,div(mul(q(i),aq(x)),q(i+1))):s,zero);
 assert(c[0]>=0n&&ge(q(2*high+1),B),"outside [0,1] bound guard");
 return {F,C0,C1,B,c};
}
function quasiConst(k){
 const ps=Array.from({length:k+1},(_,i)=>leg(i));let G=zero;
 const w=(i,j)=>mul(q((2*i+1)*(2*j+1)),sq(W(pm(ps[i],ps[j]))));
 for(let i=0;i<k;i++)for(let j=0;j<k;j++)G=add(G,w(i,j));
 for(let i=0;i<k-1;i++)G=add(G,w(k,i));
 const g=sub(div(beta(k-1),beta(k+1)),one),lambda=add(one,mul(g,q(1,2)));
 assert(gt(g,zero)&&ge(q(1,3),g),"beta ratio guard");
 const dual=dualPoly(k+1,[[k,lambda]]),B=q(2*(2*k+1)),margin=mul(g,q(1,4));
 const K=div(add(B,margin),sq(div(g,q(16))));
 const gap=minq(q(1,2),div(margin,add(mul(q(4),dual.C0),mul(q(8),mul(K,G)))));
 return {G,g,lambda,gap,margin,F:dual.F};
}
function headGap(k,p,high,lower,eta){
 let l=Math.floor((p-1)/2)-1,Chead=headConst(l),dual=dualPoly(high,lower);
 const q0=minq(q(1,80*2*high),div(eta,mul(q(960),dual.C1)));
 const gap=minq(q(1,2),div(mul(q(3,4),eta),add(mul(q(4),dual.C0),div(mul(q(8),mul(add(dual.B,eta),Chead)),sq(q0)))));
 return {k,p,l,eta,q0,Chead,dual,gap};
}
function log10q(a){
 let n=abs(a[0]).toString(),d=a[1].toString();
 return n.length-d.length+Math.log10(Number(n.slice(0,15))/10**(Math.min(15,n.length)-1))-Math.log10(Number(d.slice(0,15))/10**(Math.min(15,d.length)-1))
}
function sci(a){return Math.pow(10,log10q(a));}
// Positive margins supplied by the prior exact Bernstein packets.
const compactMargins=[
 q(34135789n,58982400000n),q(205768802657592743n,10105972148142080000n),
 q(23903520722740074347n,733973388900433920000n),q(24828868542785521811867989n,745878349409065886841569280n)
];
const marginExponents=[445,555,633,711,791];
function caseSpec(k){
 if(k===3)return {p:11,low:4,high:4,lower:null,eta:null};
 if(k<=7){
   let lower=k===4?[[3,q(1,4)],[4,q(1,4)],[5,q(1,2)]]:[[k-1,q(1,5)],[k,q(1,5)],[k+1,q(3,5)]];
   return {p:4*k-2,low:2*k-3,high:2*k-2,lower,eta:compactMargins[k-4]};
 }
 return {p:4*k-4,low:2*k-4,high:2*k-3,lower:[84,35,159,284,275,275].map((x,j)=>[k-1+j,q(x,1000)]),eta:q(1n,2n**BigInt(marginExponents[k-8]))};
}
// Exact moments using monic Jacobi multiplication (diagonally similar to
// symmetric Jacobi). All perturbed X-Jacobi matrices have positive nodes.
function moments(diag,edge,N){
 const k=diag.length;let v=Array(k).fill(zero);v[0]=one;const out=[one];
 for(let n=0;n<N;n++){
   let w=Array(k).fill(zero);
   for(let j=0;j<k;j++){
     w[j]=add(w[j],mul(diag[j],v[j]));
     if(j+1<k)w[j+1]=add(w[j+1],v[j]);
     if(j>0)w[j-1]=add(w[j-1],mul(edge[j],v[j]));
   }
   v=w;out.push(v[0]);
 }return out;
}
const evalR=(p,m)=>p.reduce((s,a,j)=>add(s,mul(a,m[j])),zero);
function gramDefect(m,l,quasi=false){
 let r=Math.floor(l/2),d=Math.floor((l-1)/2),ps=Array.from({length:r+2},(_,j)=>leg(j)),out=zero;
 const err=p=>p.reduce((s,a,j)=>add(s,mul(q(a),sub(m[j],us(j)))),zero);
 for(let i=0;i<=r;i++)for(let j=0;j<=r;j++)
   out=add(out,mul(q((2*i+1)*(2*j+1)),sq(err(pm(ps[i],ps[j])))));
 if(quasi){
   assert(l%2===0,"quasi degree");
   for(let i=0;i<r;i++)out=add(out,mul(q((2*r+3)*(2*i+1)),sq(err(pm(ps[r+1],ps[i])))));
 }else{
   for(let i=0;i<=d;i++)for(let j=0;j<=d;j++)
     out=add(out,mul(q((2*i+1)*(2*j+1)),sq(mul(q(1,2),err(pm(pm(ps[i],ps[j]),[-1n,2n]))))));
 }return out;
}
let seed=0x1a2b3c4d;
function rng(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
function sample(k,l,N,rep){
 const r=Math.floor(l/2),d=Math.floor((l-1)/2),eps=q(1n,2n**BigInt([18,26,38,52][rep%4]));
 let diag=[],edge=[zero],pivot=null;
 for(let j=0;j<k;j++){
   if(j>0){
     if(j<=r)edge.push(mul(beta(j),add(one,mul(eps,q((rng()%11)-5)))));
     else edge.push([q(1,16),one,q(64),q(2n**20n)][(rep+j)%4]);
   }
   if(j<=d)diag.push(mul(q(1,2),add(one,mul(eps,q((rng()%11)-5)))));
   else{
     let lower=j?div(edge[j],pivot):zero,ceil=q((lower[0]+lower[1]-1n)/lower[1]);
     diag.push(add(ceil,[q(1,16),one,q(256),q(2n**20n)][(rep+j)%4]));
   }
   pivot=j?sub(diag[j],div(edge[j],pivot)):diag[j];
   if(pivot[0]<=0n)return null;
 }
 // Positive LDL pivots certify all nodes positive.
 const exactDiag=diag.map((a,j)=>j<=d?q(1,2):a),exactEdge=edge.map((a,j)=>j&&j<=r?beta(j):a);
 const a=moments(diag,edge,N),b=moments(exactDiag,exactEdge,N);
 for(let n=0;n<=l;n++)assert(!sub(b[n],us(n))[0],"replacement low moments");
 const q2=gramDefect(a,l),pathGood=ge(sq(q(1,80*N)),q2);
 let pathCount=0,maxRatio=zero;
 if(pathGood)for(let n=1;n<=N;n++){
   let gap=sq(sub(a[n],b[n])),rhs=mul(sq(q(80*n)),mul(q2,sq(a[n])));
   assert(ge(rhs,gap),"head replacement inequality");
   if(q2[0]&&a[n][0])maxRatio=maxq(maxRatio,div(gap,mul(sq(q(n)),mul(q2,sq(a[n])))));
   pathCount++;
 }return {a,b,q2,pathCount,maxRatio};
}

function verifyMargins(){
 // k4--7: the exact compact Bernstein minima are from the previous packet.
 // Compare both tail constant terms using direct Jacobi moments here.
 for(let k=4;k<=7;k++){
   const sp=caseSpec(k),D=dualPoly(sp.high,sp.lower),di=Array(k).fill(q(1,2)),ed=Array.from({length:k},(_,j)=>j?beta(j):zero);
   ed[k-1]=q(1,8);const z=evalR(D.F,moments(di,ed,2*sp.high));
   ed[k-1]=zero;const t=evalR(D.F,moments(di,ed,2*sp.high)); // decoupled last diagonal
   assert(gt(z,sp.eta)&&gt(t,sp.eta),"two-parameter margin tails");
 }
 // Reconstruct the three-parameter dual polynomials from the previous
 // recurrence, and verify the denominator bit bound of each initial cell.
 const C=c=>new Map(c[0]?[["0,0,0",c]]:[]);
 const V=i=>{let e=[0,0,0];e[i]=1;return new Map([[e.join(","),one]])};
 const vars=[V(0),V(1),V(2)],Z=vars[0],A=vars[1],S=vars[2];
 function pa(a,b){let p=new Map(a);for(const[k,c]of b){let t=add(p.get(k)||zero,c);if(t[0])p.set(k,t);else p.delete(k)}return p}
 const ps=(a,c)=>new Map([...a].map(([k,v])=>[k,mul(v,c)]).filter(([k,v])=>v[0]));
 function pp(a,b){let p=new Map();for(const[k,v]of a)for(const[l,w]of b){
     let ex=k.split(",").map(Number),ey=l.split(",").map(Number),key=ex.map((x,i)=>x+ey[i]).join(",");
     let c=add(p.get(key)||zero,mul(v,w));if(c[0])p.set(key,c);else p.delete(key);
 }return p}
 function power(a,n){let p=C(one);while(n--)p=pp(p,a);return p}
 const sum=(...a)=>a.reduce(pa,new Map()),prod=(...a)=>a.reduce(pp,C(one));
 function subst(p,vs){return sum(...[...p].map(([k,c])=>ps(prod(...k.split(",").map((x,i)=>power(vs[i],Number(x)))),c)))}
 function degree(p){let d=[0,0,0];for(const[k]of p)k.split(",").map(Number).forEach((n,i)=>d[i]=Math.max(d[i],n));return d}
 function polyDual(k){
   const end=2*k-3,h=[one];for(let j=1;j<=end;j++)h.push(mul(h[j-1],beta(j)));
   const unit=j=>Array.from({length:k},(_,i)=>i===j?C(one):new Map());
   const v=Array.from({length:k-1},(_,j)=>unit(j));
   for(let n=k-2;n<end;n++){
     const x=v[n],prev=v[n-1],w=Array.from({length:k},()=>new Map());
     for(let j=0;j<k-1;j++){w[j+1]=pa(w[j+1],x[j]);if(j)w[j-1]=pa(w[j-1],ps(x[j],beta(j)));}
     w[k-2]=sum(w[k-2],pp(A,x[k-2]),pp(Z,x[k-1]));
     w[k-1]=pa(w[k-1],pp(S,x[k-1]));
     v.push(w.map((a,i)=>pa(a,ps(prev[i],neg(beta(n))))));
   }
   function norm(j){
     let p=new Map();
     for(let i=0;i<k;i++){let term=pp(v[j][i],v[j][i]);p=pa(p,i===k-1?ps(pp(Z,term),h[k-2]):ps(term,h[i]));}
     return ps(p,div(one,h[j]));
   }
   const weights=[84,35,159,284,275,275];
   return sum(norm(end),...weights.map((x,i)=>ps(norm(k-1+i),q(-x,1000))),C(q(112,1000)));
 }
 function bernAxis(p,ax,l,r){
   let vs=vars.slice();vs[ax]=pa(C(l),ps(vs[ax],sub(r,l)));
   let a=subst(p,vs),d=degree(a)[ax],out=new Map();
   for(const[k,c]of a){
     let e=k.split(",").map(Number),n=e[ax];
     for(let i=n;i<=d;i++){
       e[ax]=i;let key=e.join(","),x=add(out.get(key)||zero,mul(c,q(choose(i,n),choose(d,n))));
       if(x[0])out.set(key,x);else out.delete(key);
     }
   }return out;
 }
 const expectedBits=[[83,89,89,93,95],[88,91,98,102,107],[105,109,120,127,129],[124,134,141,147,151],[156,158,170,173,175]];
 for(let k=8;k<=12;k++){
   let P=polyDual(k),tests=[
     [subst(P,[Z,pa(A,C(one)),S]),[null,null,null],0],
     [subst(P,[Z,pa(A,C(one)),ps(S,q(-1))]),[null,null,[zero,q(1,2)]],0],
     [subst(P,[Z,A,pa(S,C(one))]),[null,[q(-1,2),one],null],3],
     [subst(P,[pa(Z,C(q(2))),A,S]),[null,[q(-1,2),one],[q(-1,2),one]],0],
     [P,[[zero,q(2)],[q(-1,2),one],[q(-1,2),one]],k===8?25:28]
   ];
   let maxExp=0;
   tests.forEach(([p,bounds,depth],i)=>{
     let a=p;for(let ax=0;ax<3;ax++)if(bounds[ax])a=bernAxis(a,ax,...bounds[ax]);
     let den=1n;for(let c of a.values())den=den/gcd(den,c[1])*c[1];
     let bits=den.toString(2).length;
     assert(bits===expectedBits[k-8][i],"initial Bernstein denominator bits");
     maxExp=Math.max(maxExp,bits+Math.max(...degree(p))*depth);
   });
   assert(maxExp===marginExponents[k-8],"margin exponent");
 }
}
verifyMargins();
const receipts=["PASS: prior two-parameter tail constants and three-parameter initial denominator/depth margin exponents."];
let quasi3=quasiConst(3);assert(!sub(quasi3.gap,q(1n,113135626441424n))[0],"k3 exact gap");
for(let k=3;k<=12;k++){
 const z=quasiConst(k);
 receipts.push("Quasi k="+k+", order "+(4*k-1)+": log10 lower gap "+log10q(z.gap).toFixed(6)+".");
}
for(let k=4;k<=12;k++){
 let spec=caseSpec(k),z=headGap(k,spec.p,spec.high,spec.lower,spec.eta);
 receipts.push("Sharp-cap k="+k+", order "+spec.p+": log10 lower gap "+log10q(z.gap).toFixed(6)+".");
}
let pathChecks=0,rules=0,quasiChecks=0,maxRatio=zero,negativeCounter=0;
// Two deterministic perturbations at each of three distinct head regimes,
// including large free terminal coefficients. This is a falsification
// check, not proof of the inequalities or an application benchmark.
for(let k of [3,4,8]){
 const spec=caseSpec(k),N=2*spec.high,l=spec.low;
 for(let rep=0;rep<2;rep++){
   let t=sample(k,l,N,rep);if(!t)continue;
   rules++;pathChecks+=t.pathCount;maxRatio=maxq(maxRatio,t.maxRatio);
 }
 const z=quasiConst(k),ll=2*k-2;
 for(let rep=0;rep<2;rep++){
   let t=sample(k,ll,2*k+2,rep);if(!t)continue;
   let q2=gramDefect(t.a,ll,true);
   if(ge(sq(div(z.g,q(16))),q2)){assert(ge(evalR(z.F,t.a),z.margin),"quasi local margin");quasiChecks++;}
 }
}
for(let k=3;k<=12;k++){
 const z=quasiConst(k);let negative=false;
 for(let i=0;i<=100;i++){
   let x=q(i,100),m=[one];for(let j=1;j<z.F.length;j++)m.push(mul(m.at(-1),x));
   if(evalR(z.F,m)[0]<0n){negative=true;break;}
 }
 assert(negative,"unconditional dual control");negativeCounter++;
}
receipts.push("Exact perturbation checks: "+rules+" positive-support Jacobi rules, "+pathChecks+
 " head-replacement moment inequalities; "+quasiChecks+" good quasi local margins. Max observed squared ratio |ΔM|²/(n² q² M²)="+sci(maxRatio).toFixed(6)+" (bound 6400).");
receipts.push("Falsification control: one-node non-low-exact rule with negative F for all "+negativeCounter+" quasi duals.");
const receipt=receipts.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
