const text=console.log;
const assert=(x,m='assert')=>{if(!x)throw Error(m)};
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t}return a}
const fact=[1n];function fac(n){while(fact.length<=n)fact.push(fact.at(-1)*BigInt(fact.length));return fact[n]}
const choose=(n,k)=>k<0||k>n?0n:fac(n)/(fac(k)*fac(n-k));
function trees(max){
 const T=[{ord:1,children:[],gam:1n,forest:1n,mult:1n}];
 for(let n=2;n<=max;n++){
  const prior=T.length;
  function rec(rem,start,c){
   if(!rem){let forest=1n,mult=1n,g=0;
    for(let j of c){const u=T[j];forest*=u.gam;mult*=u.mult*choose(g+u.ord,g);g+=u.ord}
    const gam=BigInt(n)*forest;assert(g===n-1&&mult*forest===fac(g)&&mult*gam===fac(n),'integer tree multiplicity');
    T.push({ord:n,children:c.slice(),gam,forest,mult});return}
   for(let j=start;j<prior&&T[j].ord<=rem;j++){c.push(j);rec(rem-T[j].ord,j,c);c.pop()}
  }
  rec(n-1,0,[]);
 }
 return T;
}
const ALL=trees(10);
let assoc=0,rbInt=0;
for(let i=0;i<=20;i++)for(let j=0;j<=20;j++){
 assert(choose(i+j+2,i+1)===choose(i+j+1,i)+choose(i+j+1,i+1),'RB Pascal');rbInt++;
 for(let k=0;k<=20;k++){assert(choose(i+j,i)*choose(i+j+k,i+j)===choose(j+k,j)*choose(i+j+k,i),'divided assoc');assoc++}
}
text('Divided-power algebra: '+ALL.length+' rooted-tree integer multiplicities through order 10, '+assoc+' exact associativity identities and '+rbInt+' Rota–Baxter Pascal identities.');

function ops(M,field=true){
 const mod=x=>typeof x==='bigint'?Number((x%BigInt(M)+BigInt(M))%BigInt(M)):((x%M)+M)%M;
 const add=(u,v)=>u.map((x,i)=>mod(x+v[i])),sub=(u,v)=>u.map((x,i)=>mod(x-v[i])),had=(u,v)=>u.map((x,i)=>mod(x*v[i]));
 const scale=(a,u)=>u.map(x=>mod(mod(a)*x)),dot=(u,v)=>mod(u.reduce((z,x,i)=>z+x*v[i],0)),mv=(A,v)=>A.map(r=>dot(r,v));
 const inv=a=>{a=mod(a);for(let k=1;k<M;k++)if(mod(a*k)===1)return k;throw Error('nonunit '+a+'/'+M)};
 function span(s){
  const gens=[];
  if(field){
   const piv=new Map();
   function reduce(v){v=v.slice();for(const i of [...piv.keys()].sort((a,b)=>a-b))if(v[i])v=sub(v,scale(v[i],piv.get(i)));return v}
   return {gens,contains(v){return reduce(v).every(x=>!x)},add(v){let w=reduce(v),i=w.findIndex(Boolean);if(i<0)return false;piv.set(i,scale(inv(w[i]),w));gens.push(v.slice());return true},get rank(){return gens.length},get size(){return M**gens.length}};
  }
  const encode=v=>v.reduce((z,x)=>z*M+x,0),decode=n=>{let v=Array(s);for(let i=s-1;i>=0;i--){v[i]=n%M;n=Math.floor(n/M)}return v};
  const S=new Set([0]);return {gens,contains(v){return S.has(encode(v))},add(v){
   if(this.contains(v))return false;const old=new Set(S),oldV=[...old].map(decode);let x=Array(s).fill(0);
   for(let k=1;k<M;k++){x=add(x,v);if(old.has(encode(x)))break;for(const w of oldV)S.add(encode(add(x,w)))}
   gens.push(v.slice());return true
  },get size(){return S.size},get rank(){return gens.length}};
 }
 return {M,field,mod,add,sub,had,scale,dot,mv,inv,span};
}
const contain=(S,T)=>T.gens.every(v=>S.contains(v)),same=(S,T)=>contain(S,T)&&contain(T,S);
function powers(A,cap,O){let E=[Array(A.length).fill(1)];for(let i=1;i<=cap;i++)E.push(O.mv(A,E.at(-1)));let c=E[1]??O.mv(A,E[0]),P=[E[0]];for(let i=1;i<=cap;i++)P.push(O.had(P.at(-1),c));return {E,c,P}}
function allWeights(A,T,O){const V=[];for(const t of T){let v=Array(A.length).fill(1);for(const j of t.children)v=O.had(v,O.mv(A,V[j]));V.push(v)}return V}
function qAt(A,P,n,O){return O.sub(O.scale(n,O.mv(A,P[n-1])),P[n])}
function rbAt(A,E,i,j,O){return O.sub(O.had(E[i],E[j]),O.mv(A,O.add(O.had(E[i-1],E[j]),O.had(E[i],E[j-1]))))}
function dAt(E,i,j,O){return O.sub(O.had(E[i],E[j]),O.scale(choose(i+j,i),E[i+j]))}
function clone(O,s,prev){let X=O.span(s);if(prev)for(const v of prev.gens)X.add(v);return X}
function productAdd(X,U,V,O){for(const u of U.gens)for(const v of V.gens)X.add(O.had(u,v))}
function primitiveDirect(A,E,c,P,cap,O){
 const s=A.length,G=[O.span(s),O.span(s)];
 for(let n=2;n<=cap;n++){
  let X=clone(O,s,G[n-1]);for(const v of G[n-1].gens){X.add(O.mv(A,v));X.add(O.had(c,v))}
  X.add(qAt(A,P,n,O));for(let i=2;i<=n-i;i++)productAdd(X,G[i],G[n-i],O);G.push(X);
 }
 return G;
}
function rawDirect(A,E,c,cap,O,adjacent){
 const s=A.length,G=[O.span(s),O.span(s)];
 for(let n=2;n<=cap;n++){
  let X=clone(O,s,G[n-1]);for(const v of G[n-1].gens)X.add(O.mv(A,v));
  for(let i=1;i<=n-2;i++)for(const v of G[n-i].gens)X.add(O.had(E[i],v));
  for(let i=2;i<=n-i;i++)productAdd(X,G[i],G[n-i],O);
  if(adjacent)X.add(O.sub(O.had(c,E[n-1]),O.scale(n,E[n])));
  else for(let i=1;i<=n-i;i++)X.add(rbAt(A,E,i,n-i,O));
  G.push(X);
 }
 return G;
}
function primitiveQueue(A,cap,O,keepPrefixes=false){
 const s=A.length,{E,c,P}=powers(A,cap,O),Q=Array.from({length:cap+1},()=>[]),X=O.span(s),B=[],ranks=[],prefix=[],output=[];
 for(let n=2;n<=cap;n++)Q[n].push(qAt(A,P,n,O));
 let candidates=0;
 for(let n=0;n<=cap;n++){
  for(let j=0;j<Q[n].length;j++){
   let v=Q[n][j];candidates++;
   if(!X.add(v))continue;
   B.push({g:n,v});if(n+1<=cap){Q[n+1].push(O.mv(A,v),O.had(c,v))}
   for(const w of B)if(n+w.g<=cap)Q[n+w.g].push(O.had(v,w.v));
  }
  ranks.push(X.rank);if(keepPrefixes)prefix.push(clone(O,s,X));
 }
 if(O.field)assert(B.length<=s&&candidates<=Math.max(0,cap-1)+2*s+s*(s+1)/2,'queue candidate cap');
 return {X,B,ranks,prefix,candidates,E,c,P};
}
function orderPrefix(A,b,cap,O){
 const {B,ranks,candidates,E,c,P}=primitiveQueue(A,cap,O);
 let first=null,rank=[];
 for(let g=0;g<=cap;g++){
  let ok=O.mod((g+1)*O.dot(b,P[g]))===1&&B.every(v=>v.g>g||O.dot(b,v.v)===0);
  if(!ok&&first===null)first=g+1;rank.push(ranks[g]);
 }
 return {first,rank,candidates,retained:B.length};
}
let gradeCt=0,identityCt=0,paidCt=0,nonpaidStrict=0,rawNormStrict=0,adjStrict=0,orderCt=0,quadPass=0,orderPass=0,witness=null;
function audit(A,b,cap,O){
 const s=A.length,{E,c,P}=powers(A,cap,O),T=ALL.filter(t=>t.ord<=cap+1),V=allWeights(A,T,O);
 const G=primitiveDirect(A,E,c,P,cap,O),R=rawDirect(A,E,c,cap,O,false),J=rawDirect(A,E,c,cap,O,true),F=[],U=[],Q=primitiveQueue(A,cap,O,true);
 let units=true;
 for(let n=0;n<=cap;n++){
  const X=clone(O,s,F[n-1]),Y=clone(O,s,U[n-1]);
  for(let i=0;i<T.length;i++)if(T[i].ord===n+1){
   X.add(O.sub(O.scale(T[i].forest,V[i]),P[n]));
   Y.add(O.sub(V[i],O.scale(T[i].mult,E[n])));
  }
  F.push(X);U.push(Y);
  assert(same(R[n],Y),'raw RB recurrence equality');assert(contain(G[n],X),'normalized forward inclusion');assert(same(G[n],Q.prefix[n]),'grade-first vs recurrence');
  if(n>0)units=units&&gcd(BigInt(n),BigInt(O.M))===1n;
  if(units){assert(same(G[n],X)&&same(X,Y)&&same(J[n],Y),'paid exact spaces');paidCt++}
  else{
   if(!same(G[n],X)){nonpaidStrict++;if(!witness)witness={modulus:O.M,A,grade:n,normalizedSize:X.size,generatedSize:G[n].size}}
   if(!same(X,Y))rawNormStrict++;
   if(!same(J[n],Y))adjStrict++;
  }
  if(n>=1){
   const z=O.sub(P[n],O.scale(fac(n),E[n])),z0=O.sub(P[n-1],O.scale(fac(n-1),E[n-1]));
   assert(qAt(A,P,n,O).every((x,i)=>x===O.sub(O.scale(n,O.mv(A,z0)),z)[i]),'primitive chain-defect identity');
   let r=O.sub(O.had(c,E[n-1]),O.scale(n,E[n]));assert(z.every((x,i)=>x===O.add(O.had(c,z0),O.scale(fac(n-1),r))[i]),'adjacent recurrence');identityCt+=2;
  }
  for(let i=1;i<n;i++){
   let j=n-i,newD=O.add(rbAt(A,E,i,j,O),O.mv(A,O.add(dAt(E,i-1,j,O),dAt(E,i,j-1,O))));
   assert(dAt(E,i,j,O).every((x,k)=>x===newD[k]),'RB actual vector identity');identityCt++;
  }
  const full=T.every((t,i)=>t.ord>n+1||O.mod(O.mod(t.gam)*O.dot(b,V[i]))===1);
  let quad=true,chain=true;for(let k=0;k<=n;k++){quad=quad&&O.mod((k+1)*O.dot(b,P[k]))===1;chain=chain&&O.mod(O.mod(fac(k+1))*O.dot(b,E[k]))===1}
  const silence=S=>S.gens.every(v=>!O.dot(b,v));
  assert(full===(quad&&silence(G[n]))&&full===(chain&&silence(R[n]))&&full===(chain&&silence(J[n])),'equivalent order criteria');
  if(quad)quadPass++;if(full)orderPass++;orderCt++;gradeCt++;
 }
}
let seed=84219>>>0;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
function randomTable(s,M,type){let A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>type===0?rnd(M):j>i?0:type===1&&j===i?0:rnd(M))),b=Array.from({length:s},()=>rnd(M));return {A,b}}
let fieldCt=0,ringCt=0;
for(let p of [2,3,5,7,11,17]){let O=ops(p,true);for(let s=1;s<=6;s++)for(let type=0;type<3;type++)for(let rep=0;rep<5;rep++){
 let{A,b}=randomTable(s,p,type);audit(A,b,7,O);fieldCt++;
}}
for(let M of [4,6,8,9,25,35,77]){
 let O=ops(M,false);for(let s=1;s<=(M<=9?3:2);s++)for(let type=0;type<2;type++)for(let rep=0;rep<5;rep++){
  let{A,b}=randomTable(s,M,type);audit(A,b,5,O);ringCt++;
 }
}
text('Generated defect spaces: '+fieldCt+' prime-field and '+ringCt+' composite-ring random tableaux, '+gradeCt+' grade tests, '+identityCt+' actual vector identities, '+paidCt+' unit-budget equalities. All raw RB spans exact over every ring; all normalized forward inclusions and queue/direct matches pass. Without paid units: normalized G strictly larger '+nonpaidStrict+', raw/normalized unequal '+rawNormStrict+', adjacent/raw unequal '+adjStrict+'.');
text('First exact unit-condition counterexample: '+JSON.stringify(witness)+'.');
text('Exhaustive all-tree versus quadrature/primitive, chain/RB and chain/adjacent criteria: '+orderCt+' grade checks, '+quadPass+' quadrature passes, '+orderPass+' complete order passes.');

function midpointExtrap(r,O){
 const s=r*(r+1)/2,A=Array.from({length:s},()=>Array(s).fill(0)),b=Array(s).fill(0);let start=0;
 for(let n=1;n<=r;n++){
  let w=1;for(let m=1;m<=r;m++)if(m!==n)w=O.mod(w*O.mod(n*n)*O.inv(n*n-m*m));
  let dn=O.inv(n),d2n=O.inv(2*n);
  for(let i=0;i<n;i++){for(let j=0;j<i;j++)A[start+i][start+j]=dn;A[start+i][start+i]=d2n;b[start+i]=O.mod(w*dn)}start+=n;
 }return{A,b};
}
let high=[];
for(let r=1;r<=10;r++){
 const O=ops(193,true),{A,b}=midpointExtrap(r,O),p=2*r,z=orderPrefix(A,b,p,O);
 assert(z.first===p+1,'midpoint extrap exact order '+r+' '+z.first);
 if(p<=8)audit(A,b,p,O);
 high.push([p,A.length,z.candidates,z.retained,z.rank[p-1],z.first]);
}
text('Exact stage-only high-order checker over F193: [order,stages,candidates through order+1,retained through order+1,defect rank at attained order,first failure] '+JSON.stringify(high)+'.');
function qrat(O,n,d=1){return O.mod(n*O.inv(d))}
for(let M of [35,77]){
 let O=ops(M,false),r=(n,d=1)=>qrat(O,n,d);
 let A=[[0,0,0],[r(1,2),0,0],[r(-1),r(2),0]],b=[r(1,6),r(2,3),r(1,6)];
 audit(A,b,3,O);assert(orderPrefix(A,b,3,O).first===4,'composite Kutta3');
}
text('Two composite-ring exact order-three controls and small exact midpoint-extrapolation exhaustive controls passed.');
