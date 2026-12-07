"use strict";
const z=[0n,1n],o=[1n,1n],abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],aq=a=>[abs(a[0]),a[1]],assert=(s,m)=>{if(!s)throw Error(m)};
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),fmt=a=>a[0]+"/"+a[1],pow=(a,k)=>{let x=o;while(k--)x=mul(x,a);return x};

function trees(K){
 let t=[{n:1,cs:[],fac:1n}];
 for(let n=2;n<=K;n++){
  let upto=t.length,cs=[];
  function visit(rem,i){if(!rem){let fac=BigInt(n);for(let j of cs)fac*=t[j].fac;t.push({n,cs:cs.slice(),fac});return;}
   for(let j=i;j<upto&&t[j].n<=rem;j++){cs.push(j);visit(rem-t[j].n,j);cs.pop();}}
  visit(n-1,0);
 }return t;
}
const method=(name,A,b,p)=>({name,p,A:A.map(row=>row.map(x=>Array.isArray(x)?Q(...x):Q(x))),b:b.map(x=>Array.isArray(x)?Q(...x):Q(x))});
function fact(n){let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f;}
function extrap(p){
 let A=[],b=[],st=0;
 for(let k=1;k<=p;k++){
  const l=Q(((p-k)%2?-1n:1n)*BigInt(k)**BigInt(p-1),fact(k-1)*fact(p-k));
  for(let i=0;i<k;i++){const row=Array(st+i+1).fill(z);for(let j=0;j<i;j++)row[st+j]=Q(1,k);A.push(row);b.push(mul(l,Q(1,k)));}
  st+=k;
 }
 A=A.map(row=>row.concat(Array(st-row.length).fill(z)));return {name:"Euler extrapolation "+p,A,b,p};
}
const rk4=method("classical RK4",[[0,0,0,0],[[1,2],0,0,0],[0,[1,2],0,0],[0,0,1,0]],[[1,6],[1,3],[1,3],[1,6]],4);
const r38=method("three-eighths",[[0,0,0,0],[[1,3],0,0,0],[[-1,3],1,0,0],[1,-1,1,0]],[[1,8],[3,8],[3,8],[1,8]],4);
const methods=[
 ...Array.from({length:6},(_,i)=>extrap(i+1)),
 method("Ralston2",[[0,0],[[2,3],0]],[[1,4],[3,4]],2),
 method("SSPRK3",[[0,0,0],[1,0,0],[[1,4],[1,4],0]],[[1,6],[1,6],[2,3]],3),
 rk4,r38,
 method("backward Euler",[[1]],[1],1),
 method("implicit midpoint",[[[1,2]]],[1],2),
 method("trapezoidal",[[0,0],[[1,2],[1,2]]],[[1,2],[1,2]],2)
];
const product=xs=>xs.reduce(mul,o);
const dotSparse=(a,b)=>sum(a.flatMap((x,i)=>x[0]&&b[i][0]?[mul(x,b[i])]:[]));
function treeWeights(A,b,t){
 const phi=[],s=b.length;
 for(let u of t){
  let v=Array(s).fill(o);
  for(let j of u.cs)v=v.map((x,i)=>mul(x,dotSparse(A[i],phi[j])));
  phi.push(v);
 }
 return phi.map(v=>dotSparse(b,v));
}
function calibration(t,n){
 const roots=t.map((u,i)=>[u,i]).filter(([u])=>u.n===n),vars=[],rootChildren=[];
 function subtree(k){
  const u=t[k],child=u.cs.map(subtree),id=vars.length;
  vars.push({terms:[{a:o,child}],tree:k});return id;
 }
 for(let [u] of roots)rootChildren.push(u.cs.map(subtree));
 const descendants=vars.length,alpha=[];
 for(let l=0;l<3;l++){
  const row=roots.map((_,j)=>Q(((j+1)*(2*l+3)+l)%7-3,3*roots.length));alpha.push(row);
  vars.push({terms:row.map((a,j)=>({a,child:rootChildren[j]}))});
 }
 return {vars,alpha,roots:roots.map(([_,i])=>i),descendants};
}
function rhs(v,Y){return sum(v.terms.flatMap(q=>q.a[0]?[mul(q.a,product(q.child.map(j=>Y[j])))]:[]));}
// Repeated triangular tree calibration from arbitrary initial stage values.
function variableInitial(A,b,vars,h,init){
 const s=b.length,N=vars.length,Y=Array.from({length:s},()=>Array(N).fill(z)),K=Array.from({length:s},()=>Array(N).fill(z));
 for(let v=0;v<N;v++){
  for(let i=0;i<s;i++)K[i][v]=rhs(vars[v],Y[i]);
  for(let i=0;i<s;i++)Y[i][v]=add(init[v],mul(h,dotSparse(A[i],K.map(k=>k[v]))));
 }
 return Array.from({length:N},(_,v)=>add(init[v],mul(h,dotSparse(b,K.map(k=>k[v])))));
}
let repeatedDesc=0,repeatedOut=0;
for(const m of methods){
 const t=trees(m.p+1),w=treeWeights(m.A,m.b,t),cal=calibration(t,m.p+1);
 for(const hs of [[Q(1,3),Q(1,2),Q(1,6)],[Q(1,4),Q(1,4),Q(1,2)],[Q(2,5),Q(3,5)]]){
  let x=z,hsum=z,Y=Array(cal.vars.length).fill(z);
  for(const h of hs){
   Y=variableInitial(m.A,m.b,cal.vars,h,Y);x=add(x,h);hsum=add(hsum,pow(h,m.p+1));
   for(let i=0;i<cal.descendants;i++){
    const u=t[cal.vars[i].tree];assert(eq(Y[i],div(pow(x,u.n),Q(u.fac))),"multistep paid descendant");repeatedDesc++;
   }
   for(let l=0;l<cal.alpha.length;l++){
    const exact=mul(pow(x,m.p+1),sum(cal.roots.map((i,j)=>div(cal.alpha[l][j],Q(t[i].fac)))));
    const error=mul(hsum,sum(cal.roots.map((i,j)=>mul(cal.alpha[l][j],sub(w[i],Q(1,t[i].fac))))));
    assert(eq(sub(Y[cal.descendants+l],exact),error),"multistep contraction");repeatedOut++;
   }
  }
 }
}
// Exact rational polynomial helpers.
const trim=a=>{while(a.length>1&&!a.at(-1)[0])a.pop();return a};
const pa=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||z,b[i]||z)));
const ps=(a,k)=>trim(a.map(x=>mul(x,k)));
function pm(a,b){let c=Array(a.length+b.length-1).fill(z);for(let i=0;i<a.length;i++)if(a[i][0])for(let j=0;j<b.length;j++)if(b[j][0])c[i+j]=add(c[i+j],mul(a[i],b[j]));return trim(c);}
function pp(a,k){let c=[o];while(k--)c=pm(c,a);return c}
const pd=a=>a.length===1?[z]:a.slice(1).map((x,i)=>mul(x,Q(i+1)));
const pi=a=>[z,...a.map((x,i)=>div(x,Q(i+1)))];
function pe(a,x){let v=z;for(let j=a.length-1;j>=0;j--)v=add(mul(v,x),a[j]);return v}
function pc(a,b){let v=[z];for(let j=a.length-1;j>=0;j--)v=pa(pm(v,b),[a[j]]);return v}
const coef=(a,i)=>a[i]||z;
function unique(xs){return [...new Map(xs.map(x=>[fmt(x),x])).values()].sort((a,b)=>lt(a,b)?-1:lt(b,a)?1:0)}
function cardinal(nodes,j){
 let L=[o];for(let k=0;k<nodes.length;k++)if(k!==j)L=ps(pm(L,[neg(nodes[k]),o]),div(o,sub(nodes[j],nodes[k])));
 return L;
}
function hermite(nodes,val,der){
 let G=[z];
 for(let j=0;j<nodes.length;j++){
  const v=val(nodes[j]),d=der(nodes[j]);if(!v[0]&&!d[0])continue;
  const L=cardinal(nodes,j);
  const slope=sub(d,mul(Q(2),mul(v,pe(pd(L),nodes[j]))));
  G=pa(G,pm(pm(L,L),[sub(v,mul(slope,nodes[j])),slope]));
 }
 return G;
}
const grid=(N,h)=>Array.from({length:N+1},(_,i)=>mul(Q(i),h));
const clocks=m=>m.A.map(sum);
function samples(m,N,h){const c=clocks(m);return Array.from({length:N},(_,n)=>c.map(x=>mul(h,add(Q(n),x))))}
function prep(m,N,h,G,W,chi){
 const Gd=pd(G),Wd=pd(W);
 return samples(m,N,h).map(row=>row.map(x=>({g:pe(Gd,x),w:pe(Wd,x),G:pe(G,x),chi:pe(chi,x)})));
}
function amplifyStep(m,h,state,S,M){
 const gs=S.map(a=>a.g),ws=S.map(a=>a.w);
 const uStages=m.A.map(row=>add(state[1],mul(h,dotSparse(row,gs))));
 const vs=S.map((a,i)=>mul(M,mul(a.chi,sub(uStages[i],a.G))));
 return [add(state[0],mul(h,sum(m.b))),add(state[1],mul(h,dotSparse(m.b,gs))),
         add(state[2],mul(h,dotSparse(m.b,ws))),add(state[3],mul(h,dotSparse(m.b,vs)))];
}
const difference=(a,b)=>a.map((x,i)=>sub(x,b[i]));
const eqvec=(a,b)=>a.length===b.length&&a.every((x,i)=>eq(x,b[i]));
function floorQ(x){return x[0]>=0n?x[0]/x[1]:(x[0]-x[1]+1n)/x[1]}
function groupTime(m){
 const c=clocks(m),G=new Map();
 for(let i=0;i<c.length;i++){
  const k=floorQ(c[i]),alpha=sub(c[i],Q(k)),key=fmt(alpha);
  if(!G.has(key))G.set(key,{alpha,ints:[],weight:z});
  const g=G.get(key);g.ints.push(Number(k));g.weight=add(g.weight,m.b[i]);
 }
 const g=[...G.values()].find(g=>g.weight[0]!==0n);assert(g,"nonzero congruence class");
 const M=Math.max(2,...g.ints.map(k=>k+1)),N=Math.max(M+2,...g.ints.map(k=>M-k+1)),h=Q(1,N),star=mul(h,add(Q(M),g.alpha));
 assert(lt(h,star)&&lt(star,o),"target interior time");
 let wt=z;
 const SS=samples(m,N,h);
 for(let n=0;n<N;n++)for(let i=0;i<m.b.length;i++)if(eq(SS[n][i],star)){assert(n>0,"no initial t*");wt=add(wt,m.b[i]);}
 assert(eq(wt,g.weight),"sample aggregation");
 return {N,h,star,wt,SS};
}
const oddClock=method("signed exterior-clock ERK",[[0,0,0],[[-3,2],0,0],[2,0,0]],[-2,1,2],1);
const finiteMethods=[methods[0],methods[6],rk4,r38,methods[10],methods[11],methods[12],oddClock];
let finiteLocals=0,finiteGlobal=0,hermiteChecks=0;
const finiteRows=[];
for(const m of finiteMethods){
 const {N,h,star,wt,SS}=groupTime(m),gn=grid(N,h),nodes=unique([...gn,...SS.flat()]);
 const G=hermite(nodes,x=>lt(x,h)?z:o,()=>z),chi=cardinal(nodes,nodes.findIndex(x=>eq(x,star)));
 for(const x of nodes){assert(eq(pe(pd(G),x),z)&&eq(pe(G,x),lt(x,h)?z:o),"Hermite G");assert(eq(pe(chi,x),eq(x,star)?o:z),"cardinal chi");hermiteChecks+=3;}
 const S=prep(m,N,h,G,[z],chi);
 const exact=n=>[gn[n],pe(G,gn[n]),z,z];
 for(const M of [z,Q(3),Q(17)]){
  let Y=exact(0);
  for(let n=0;n<N;n++){
   const d=difference(amplifyStep(m,h,exact(n),S[n],M),exact(n+1));
   assert(eqvec(d,[z,n===0?Q(-1):z,z,z]),"fixed exact-start defects");finiteLocals++;
   Y=amplifyStep(m,h,Y,S[n],M);
  }
  assert(eqvec(difference(Y,exact(N)),[z,Q(-1),z,neg(mul(M,mul(h,wt)))]),"unbounded propagated error");finiteGlobal++;
 }
 finiteRows.push({method:m.name,N,h:fmt(h),star:fmt(star),weight:fmt(wt),nodes:nodes.length});
}
let rankingLocals=0,rankingGlobal=0;
{
 const N=2,h=o,gn=grid(N,h),nodes=unique([...gn,...samples(rk4,N,h).flat(),...samples(r38,N,h).flat()]);
 const Gu=hermite(nodes,()=>z,x=>eq(x,Q(1,2))?Q(3,2):z);
 const Gw=hermite(nodes,()=>z,x=>eq(x,Q(1,3))?Q(16,3):z);
 const chi=cardinal(nodes,nodes.findIndex(x=>eq(x,Q(3,2))));
 for(const m of [rk4,r38]){
  const S=prep(m,N,h,Gu,Gw,chi),is4=m===rk4,exact=n=>[Q(n),z,z,z];
  for(const M of [z,o,Q(3),Q(17)]){
   let Y=exact(0);
   for(let n=0;n<N;n++){
    const d=difference(amplifyStep(m,h,exact(n),S[n],M),exact(n+1));
    assert(eqvec(d,n===0?[z,is4?o:z,is4?z:Q(2),z]:[z,z,z,z]),"matched local ranking");rankingLocals++;
    Y=amplifyStep(m,h,Y,S[n],M);
   }
   const e=difference(Y,exact(N));assert(eqvec(e,is4?[z,o,z,mul(Q(2,3),M)]:[z,z,Q(2),z]),"ranking reversal endpoints");
   if(eq(M,Q(3))||eq(M,z)){
    const norm2=sum(e.map(x=>mul(x,x)));assert(eq(norm2,is4?(eq(M,z)?o:Q(5)):Q(4)),"ranking squared norm");
   }
   rankingGlobal++;
  }
 }
}
// Principal cutoff coefficient formula from homogeneous stage polynomials.
function stagePolys(m,t,theta){
 const Y=[];
 for(const u of t){
  const K=m.b.map((_,i)=>u.cs.reduce((v,j)=>pm(v,Y[j][i]),[o]));
  const init=div(pow(theta,u.n),Q(u.fac));
  Y.push(m.A.map(row=>pa([init],[z,...row.reduce((v,a,i)=>pa(v,ps(K[i],a)),[z])])));
 }
 return Y;
}
function rootSlope(m,t,idx,Y){
 const u=t[idx];return m.b.map((_,i)=>ps(u.cs.reduce((v,j)=>pm(v,Y[j][i]),[o]),Q(u.fac)));
}
function binom(n,k){return fact(n)/(fact(k)*fact(n-k))}
let gammaChecks=0,localPolyChecks=0,bulkCases=0,boundaryCases=0;
const cutoffRows=[];
for(const m of methods){
 const p=m.p,n=p+1,t=trees(n),weights=treeWeights(m.A,m.b,t);
 const Y1=stagePolys(m,t,o),t0=Q(2,5),theta=add(o,t0),Ytheta=stagePolys(m,t,theta),c=clocks(m);
 let countBulk=0,countBoundary=0;
 for(let i=0;i<t.length;i++)if(t[i].n===n){
  const rel=sub(mul(Q(t[i].fac),weights[i]),o);if(!rel[0])continue;
  const F=rootSlope(m,t,i,Y1),Ft=rootSlope(m,t,i,Ytheta);
  const gamma=Array.from({length:p+1},(_,k)=>div(sub(sum(m.b.map((b,j)=>mul(b,mul(pow(c[j],k),coef(F[j],p-k))))),Q(binom(p,k))),Q(fact(k))));
  assert(eq(gamma[0],rel),"gamma0 relative principal");gammaChecks++;
  const C=sum(gamma.map((g,k)=>mul(g,Q((k%2?-1n:1n)*fact(k)))));
  let kap,expected;
  if(C[0]){
   kap=pm(pp([z,o],p),pp([o,Q(-1)],p));expected=mul(C,pe(pi(kap),o));countBulk++;bulkCases++;
  }else{
   let K=p;while(K>0&&!gamma[K][0])K--;assert(K>=1,"boundary case order");
   kap=ps(pm(pp([z,o],K-1),pp([o,Q(-1)],p)),div(o,Q(fact(K-1))));
   expected=neg(gamma[K]);countBoundary++;boundaryCases++;
  }
  let D=[z],der=kap;
  for(let k=0;k<=p;k++){D=pa(D,ps(pm(pp([o,o],k),der),gamma[k]));der=pd(der);}
  assert(expected[0]!==0n&&eq(pe(pi(D),o),expected),"nonzero cutoff integral");gammaChecks++;
  // Direct local polynomial step at shifted exact point, independent gamma expansion.
  const numerical=[z,...m.b.reduce((v,b,j)=>pa(v,ps(pm(pc(kap,[t0,c[j]]),Ft[j]),b)),[z])];
  const exact=pi(ps(pm(pc(kap,[t0,o]),pp([theta,o],p)),Q(n)));
  const diff=pa(numerical,ps(exact,Q(-1)));
  for(let j=0;j<=p;j++){assert(!coef(diff,j)[0],"paid lower local polynomial");localPolyChecks++}
  assert(eq(coef(diff,n),pe(D,t0)),"direct cutoff principal polynomial");localPolyChecks++;
 }
 cutoffRows.push({method:m.name,order:p,bulkCases:countBulk,boundaryCases:countBoundary});
}
assert(bulkCases>0&&boundaryCases>0,"both cutoff cases covered");
const globalReceipt={status:"PASS",repeatedDescendants:repeatedDesc,repeatedSharedOutputs:repeatedOut,
 finiteExactStartDefects:finiteLocals,finiteGlobalErrors:finiteGlobal,hermiteAndCardinalChecks:hermiteChecks,
 finiteRows,rankingExactStartDefects:rankingLocals,rankingGlobalErrors:rankingGlobal,
 gammaAndIntegralChecks:gammaChecks,directLocalPolynomialChecks:localPolyChecks,bulkCases,boundaryCases,cutoffRows};
console.log(JSON.stringify(globalReceipt,null,2));
