const text = console.log;


const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t}return a};
const rat=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error('zero divisor');if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]};
const Z=rat(0),O=rat(1),nz=a=>a[0]!==0n;
const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const pow=(a,k)=>rat(a[0]**BigInt(k),a[1]**BigInt(k));
const sum=a=>a.reduce(add,Z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),mv=(A,v)=>A.map(r=>dot(r,v)),had=(a,b)=>a.map((x,i)=>mul(x,b[i]));
const fac=n=>{let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a};
const comb=(n,k)=>fac(n)/(fac(k)*fac(n-k));
const assert=(x,msg="assert")=>{if(!x)throw Error(msg)};
function spanQ(n){const rows=new Map();return {add(v){v=v.slice();for(let i=0;i<n;i++){if(!nz(v[i]))continue;if(rows.has(i)){const c=v[i],r=rows.get(i);v=v.map((x,j)=>sub(x,mul(c,r[j])))}else{let a=v[i];rows.set(i,v.map(x=>div(x,a)));return true}}return false},get rank(){return rows.size}}}

function polynomial(A,b){let v=Array(A.length).fill(O),c=[];for(let i=0;i<A.length;i++){c.push(dot(b,v));v=mv(A,v)}assert(v.every(x=>!nz(x)));return c}

function distributions(k,sharedZero){
 const d=2*k-1,raw=[];
 for(let i=0;i<=d;i++){let x=rat(i+1,2*k+1),w=rat(comb(d,i));if(sharedZero)w=div(w,x);raw.push({x,w,sign:i%2?1:-1})}
 const total=sum(raw.map(q=>q.w)),groups=[1,-1].map(s=>raw.filter(q=>q.sign===s));
 if(!sharedZero)return groups.map(q=>{let mass=sum(q.map(t=>t.w));return q.map(t=>[t.x,div(t.w,mass)])});
 return {groups,total};
}

let seed=314159>>>0;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
function F(p){
 const mod=x=>((x%p)+p)%p,add=(a,b)=>mod(a+b),mul=(a,b)=>mod(a*b),sub=(a,b)=>mod(a-b),inv=a=>{for(let j=1;j<p;j++)if(mod(a*j)===1)return j;throw Error('no unit')};
 const dot=(a,b)=>mod(a.reduce((z,x,i)=>z+x*b[i],0)),mv=(A,v)=>A.map(r=>dot(r,v)),rm=(v,A)=>A[0].map((x,j)=>dot(v,A.map(r=>r[j]))),had=(a,b)=>a.map((x,i)=>mod(x*b[i]));
 function span(n){let rows=new Map();return {add(v){v=v.slice();for(let i=0;i<n;i++){if(v[i]===0)continue;if(rows.has(i)){let c=v[i],r=rows.get(i);v=v.map((x,j)=>sub(x,mul(c,r[j])))}else{let c=inv(v[i]);rows.set(i,v.map(x=>mul(x,c)));return true}}return false},get rank(){return rows.size}}}
 function closure(apply,n,output){let B=[],S=span(n),queue=[Array(n).fill(1)];for(let ptr=0;ptr<queue.length;ptr++){let v=queue[ptr];if(!S.add(v))continue;B.push(v);if(output)assert(output(v)===0,'paired difference');queue.push(apply(v));for(const w of B)queue.push(had(v,w))}return B}
 function solve(A,y){A=A.map((r,i)=>r.concat([y[i]]));let n=A.length;for(let i=0;i<n;i++){let k=A.findIndex((r,j)=>j>=i&&r[i]);assert(k>=i,'singular');[A[i],A[k]]=[A[k],A[i]];let v=inv(A[i][i]);A[i]=A[i].map(x=>mul(x,v));for(let j=0;j<n;j++)if(j!==i&&A[j][i]){let c=A[j][i];A[j]=A[j].map((x,k)=>sub(x,mul(c,A[i][k])))}}return A.map(r=>r[n])}
 return {p,mod,dot,mv,rm,had,span,closure,solve,mul,sub};
}

function reduce(f,A,b){
 let s=A.length,blocks=[Array.from({length:s},(_,i)=>i)];
 while(true){
  let next=[];
  for(const B of blocks){
   let group=new Map();
   for(const i of B){let k=blocks.map(C=>f.mod(C.reduce((z,j)=>z+A[i][j],0))).join(',');if(!group.has(k))group.set(k,[]);group.get(k).push(i)}
   next.push(...group.values());
  }
  next.sort((a,b)=>a[0]-b[0]);if(next.length===blocks.length){blocks=next;break}blocks=next;
 }
 let C=blocks.map(B=>blocks.map(D=>f.mod(D.reduce((z,j)=>z+A[B[0]][j],0)))),w=blocks.map(B=>f.mod(B.reduce((z,i)=>z+b[i],0))),live=new Set(w.flatMap((x,i)=>x?[i]:[]));
 let count=-1;while(count!==live.size){count=live.size;for(const i of [...live])for(let j=0;j<C.length;j++)if(C[i][j])live.add(j)}
 let idx=[...live].sort((a,b)=>a-b);return {A:idx.map(i=>idx.map(j=>C[i][j])),b:idx.map(i=>w[i]),blocks:blocks.length};
}

function caps(r,d){
 let P=[[BigInt(r-1),BigInt(r-1)]];
 for(let i=0;i<d;i++){
  let Q=[];for(const[h,g]of P)Q.push([h+g,g],[h+1n,h+1n]);
  Q=Q.filter(([h,g],i)=>!Q.some(([x,y],j)=>j!==i&&x>=h&&y>=g&&(x>h||y>g||j<i)));
  P=Q;
 }
 return [P.reduce((m,[h,g])=>h>m?h:m,0n),P.reduce((m,[h,g])=>g>m?g:m,0n)];
}



function filteredQ(apply,n,output){
 const S=spanQ(n),B=[],Q=[{g:0n,v:Array(n).fill(O),op:'leaf',ij:[]}];
 let candidates=0;
 while(Q.length){
  Q.sort((a,b)=>a.g<b.g?-1:a.g>b.g?1:0);
  const x=Q.shift();candidates++;if(!S.add(x.v))continue;
  const i=B.length;B.push(x);
  if(output&&nz(output(x.v))){
   const V=[],G=[];
   for(const b of B){let v,g;if(b.op==='leaf'){v=Array(n).fill(O);g=0n}else if(b.op==='A'){v=apply(V[b.ij[0]]);g=G[b.ij[0]]+1n}else{let[j,k]=b.ij;v=had(V[j],V[k]);g=G[j]+G[k]}
    assert(g===b.g&&v.every((y,k)=>eq(y,b.v[k])),'DAG replay');V.push(v);G.push(g);
   }
   assert(B.length<=n&&candidates<=1+n+n*(n+1)/2,'candidate cap');
   return {order:x.g+1n,rank:B.length,candidates,dag:B.map(b=>({op:b.op,ij:b.ij}))};
  }
  Q.push({g:x.g+1n,v:apply(x.v),op:'A',ij:[i]});
  if(x.g)for(let j=0;j<B.length;j++)if(B[j].g)Q.push({g:x.g+B[j].g,v:had(x.v,B[j].v),op:'P',ij:[i,j]});
 }
 assert(B.length<=n&&candidates<=1+n+n*(n+1)/2,'candidate cap');
 return {order:null,rank:B.length,candidates};
}
function sharedSigned(L,ms,k){
 const{groups,total}=distributions(k,true),start=L+ms.reduce((a,b)=>a+b,0),s=start+k,W=rat(1,start===1?1:2),eps=div(W,mul(rat(2),total));
 const starts=[L];for(const m of ms)starts.push(starts.at(-1)+m);
 return groups.map(group=>{
  let A=Array.from({length:s},()=>Array(s).fill(Z));
  for(let i=1;i<L;i++)A[i][i-1]=O;
  for(let ell=0;ell<=ms.length;ell++){
   const xs=ell<ms.length?Array.from({length:ms[ell]},(_,i)=>rat(i+1)):group.map(q=>q.x);
   for(let i=0;i<xs.length;i++){
    let row=A[starts[ell]+i],x=xs[i];
    if(ell===0){row[L-1]=x;if(L>1)row[L-2]=neg(x)}
    else{
     const m=ms[ell-1];for(let j=0;j<=m;j++){let q=rat((m-j)%2?-comb(m,j):comb(m,j)),ind=j?starts[ell-1]+j-1:0;row[ind]=mul(x,q)}
    }
   }
  }
  const tail=group.map(q=>mul(eps,q.w)),b=[sub(W,sum(tail))];
  if(start>1)b.push(...Array(start-1).fill(div(sub(O,W),rat(start-1))));
  b.push(...tail);
  assert(eq(sum(b),O)&&b.every(x=>x[0]>0n));return {A,b};
 });
}
function checkShared(L,ms,k){
 let [a,b]=sharedSigned(L,ms,k),s=a.A.length,r=L+1,d=s-r,g=L;
 let v=Array(s).fill(O),w=v.slice();for(let i=0;i<L;i++){v=mv(a.A,v);w=mv(b.A,w)}
 for(const m of ms){v=mv(a.A,v.map(x=>pow(x,m)));w=mv(b.A,w.map(x=>pow(x,m)));g=m*g+1}
 const order=BigInt(2*k*g+1),p=polynomial(a.A,a.b),q=polynomial(b.A,b.b);
 assert(p.every((x,i)=>eq(x,q[i]))&&p[r-1][0]>0n&&p.slice(r).every(x=>!nz(x)),'fixed degree');
 assert(nz(sub(dot(a.b,v.map(x=>pow(x,2*k))),dot(b.b,w.map(x=>pow(x,2*k))))),'exact top witness');
 let C=Array(s).fill(O);for(let i=1;i<=s;i++){C=mv(a.A,C);if(ms.length)assert(C.slice(L+ms[0]).every(x=>!nz(x)),'chain invisibility')}
 let f=filteredQ(x=>mv(a.A,x.slice(0,s)).concat(mv(b.A,x.slice(s))),2*s,x=>sub(dot(a.b,x.slice(0,s)),dot(b.b,x.slice(s))));
 assert(f.order===order,'earliest '+[L,ms,k,f.order,order]);
 assert(filteredQ(x=>mv(a.A,x),s).rank===s&&filteredQ(x=>mv(b.A,x),s).rank===s,'minimal reachability');
 let [H,G]=caps(r,d),newN=BigInt(d*(s-1));for(let t=1;t<=d;t++)newN+=BigInt(d-t+1)*caps(r,t)[1];let oldN=BigInt(d)*G;
 assert(order<=BigInt(r)+H+G+(newN<oldN?newN:oldN),'finite upper');
 return {order:Number(order),dag:f.dag.length,s,r,d,candidates:f.candidates};
}
let signedCt=0,maxOrder=0,maxDag=0,maxDef=0;
for(let L of [1,2,4,7])for(let ms of [[],[2],[3],[4],[3,3],[2,3],[3,2,3],[3,3,3]])for(let k of [2,3,4]){
 let z=checkShared(L,ms,k);signedCt++;maxOrder=Math.max(maxOrder,z.order);maxDag=Math.max(maxDag,z.dag);maxDef=Math.max(maxDef,z.d);
}
for(let a of [4,5,6]){let z=checkShared(1,Array(a).fill(3),2);signedCt++;maxOrder=Math.max(maxOrder,z.order);maxDag=Math.max(maxDag,z.dag);maxDef=Math.max(maxDef,z.d)}
text('Shared-origin signed ERK lower: '+signedCt+' exact paired grade-filtered cases, r fixed even for six amplifiers, max defect '+maxDef+', largest first difference '+maxOrder+', largest compressed witness basis '+maxDag+' nodes; all positive output weights, common stability degree and full reachability.');

function appendHidden(A0,b0,a,lambda,scaled){
 const n=A0.length,s=n+3*a+2,A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>i<n&&j<n?A0[i][j]:Z)),b=b0.concat(Array(s-n).fill(Z));
 b[0]=add(b[0],lambda);b[s-2]=mul(rat(-2),lambda);b[s-1]=lambda;
 let scales=[];for(let ell=0;ell<=a;ell++){
  let rho=rat(scaled?11+ell:1),m=ell<a?3:2;scales.push(rho);
  for(let j=1;j<=m;j++){
   let x=mul(rho,rat(j)),row=A[n+3*ell+j-1];
   if(!ell)row[0]=x;else for(let k=0;k<=3;k++){let q=rat((3-k)%2?-comb(3,k):comb(3,k)),ind=k?n+3*(ell-1)+k-1:0;row[ind]=mul(x,q)}
  }
 }
 return {A,b,scales};
}
const R=(n,d=1)=>rat(n,d),baseRows=[
 {p:1,A:[[]],b:[R(1)]},
 {p:2,A:[[],[R(1)]],b:[R(1,2),R(1,2)]},
 {p:4,A:[[],[R(1,2)],[R(0),R(1,2)],[R(0),R(0),R(1)]],b:[R(1,6),R(1,3),R(1,3),R(1,6)]},
 {p:4,A:[[],[R(1,3)],[R(-1,3),R(1)],[R(1),R(-1),R(1)]],b:[R(1,8),R(3,8),R(3,8),R(1,8)]},
 {p:5,A:[[],[R(1,4)],[R(3,32),R(9,32)],[R(1932,2197),R(-7200,2197),R(7296,2197)],[R(439,216),R(-8),R(3680,513),R(-845,4104)],[R(-8,27),R(2),R(-3544,2565),R(1859,4104),R(-11,40)]],b:[R(16,135),R(0),R(6656,12825),R(28561,56430),R(-9,50),R(2,55)]}
];
function trees(max){
 const T=[{ord:1,children:[],gam:1n}];
 for(let n=2;n<=max;n++){
  const prior=T.length;
  function rec(rem,start,c){
   if(!rem){let gam=BigInt(n);for(let j of c)gam*=T[j].gam;T.push({ord:n,children:c.slice(),gam});return}
   for(let j=start;j<prior&&T[j].ord<=rem;j++){c.push(j);rec(rem-T[j].ord,j,c);c.pop()}
  }
  rec(n-1,0,[]);
 }
 return T;
}
function treeWeights(A,T){
 const V=[];for(let t of T){let v=Array(A.length).fill(O);for(let j of t.children)v=had(v,mv(A,V[j]));V.push(v)}return V;
}
function exactOrder(A,b,p){
 const T=trees(p+1),V=treeWeights(A,T);
 assert(T.every((t,i)=>t.ord>p||eq(mul(rat(t.gam),dot(b,V[i])),O)),'base exact conditions');
 assert(T.some((t,i)=>t.ord===p+1&&!eq(mul(rat(t.gam),dot(b,V[i])),O)),'base exact order');
}
function exactStep(A,b,h,a){
 const d=a+2,K=[];
 for(let i=0;i<A.length;i++){
  let Y=Array(d).fill(Z);
  for(let j=0;j<i;j++)for(let c=0;c<d;c++)Y[c]=add(Y[c],mul(A[i][j],K[j][c]));
  Y=Y.map(y=>mul(h,y));const k=[O];for(let j=1;j<=a;j++)k.push(pow(Y[j-1],3));k.push(pow(Y[a],2));K.push(k);
 }
 const out=Array(d).fill(Z);for(let i=0;i<A.length;i++)for(let j=0;j<d;j++)out[j]=add(out[j],mul(b[i],K[i][j]));
 return out.map(x=>mul(h,x));
}
function live(A,b){
 let S=new Set(b.flatMap((w,i)=>nz(w)?[i]:[])),old=-1;
 while(old!==S.size){old=S.size;for(let i of [...S])for(let j=0;j<A.length;j++)if(nz(A[i][j]))S.add(j)}return S.size;
}
let embCt=0,preserved=0,ivpCt=0,minCt=0,embMax=0;
for(let base of baseRows){
 const A0=base.A.map(r=>r.concat(Array(base.A.length-r.length).fill(Z))),b0=base.b,n=A0.length;
 exactOrder(A0,b0,base.p);assert(filteredQ(v=>mv(A0,v),n).rank===n&&live(A0,b0)===n,'base minimal');
 for(let a=0;a<=3;a++)for(let scaled of [false,true]){
  let lambda=R((a%2)?-2:1,7),{A,b,scales}=appendHidden(A0,b0,a,lambda,scaled),s=A.length,p=polynomial(A0,b0),q=polynomial(A,b),ord=3**(a+1);
  assert(eq(sum(b),sum(b0))&&q.every((x,i)=>eq(x,p[i]??Z)),'same polynomial');
  let f=filteredQ(v=>mv(A0,v.slice(0,n)).concat(mv(A,v.slice(n))),n+s,v=>sub(dot(b,v.slice(n)),dot(b0,v.slice(0,n))));
  assert(f.order===BigInt(ord),'hidden first difference '+[n,a,scaled,f.order]);
  if(ord>base.p+1){exactOrder(A,b,base.p);preserved++}
  if(scaled){assert(filteredQ(v=>mv(A,v),s).rank===s&&live(A,b)===s,'hidden minimality');minCt++}
  let sigma=O;for(let j=0;j<a;j++)sigma=mul(R(6),pow(mul(sigma,scales[j]),3));
  for(let h of [R(1,3),R(-2,5)]){
   let x=exactStep(A0,b0,h,a),y=exactStep(A,b,h,a),delta=y.map((z,i)=>sub(z,x[i])),formula=mul(mul(R(2),lambda),mul(pow(mul(sigma,scales[a]),2),pow(h,ord)));
   assert(delta.slice(0,-1).every(z=>!nz(z))&&eq(delta.at(-1),formula)&&nz(formula),'exact IVP witness');ivpCt++;
  }
  embCt++;embMax=Math.max(embMax,ord);
 }
}
text('Hidden perturbation: '+embCt+' exact rational embedded pairs in five order-1/2/4/5 bases (base order conditions independently enumerated), '+preserved+' preserving exact order and principal tree grade, '+minCt+' scaled minimal extensions, '+ivpCt+' exact triangular-polynomial one-step contrasts, max first difference '+embMax+'.');



function linearSpan(f,n){
 const rows=new Map(),inv=x=>{for(let j=1;j<f.p;j++)if(f.mul(x,j)===1)return j;throw Error('zero')};
 function reduce(v){v=v.slice();for(const i of [...rows.keys()].sort((a,b)=>a-b)){let c=v[i],r=rows.get(i);if(c)v=v.map((x,j)=>f.sub(x,f.mul(c,r[j])))}return v}
 return {contains(v){return reduce(v).every(x=>!x)},add(v){v=reduce(v);let i=v.findIndex(Boolean);if(i<0)return false;let a=inv(v[i]);rows.set(i,v.map(x=>f.mul(x,a)));return true},get rank(){return rows.size}};
}
function chainBases(f,A,b){
 const n=A.length,F=linearSpan(f,n),R=linearSpan(f,n),E=[],W=[];
 let v=Array(n).fill(1);while(F.add(v)){E.push({v,g:E.length});v=f.mv(A,v)}
 v=b.slice();while(R.add(v)){W.push({v,g:W.length});v=f.rm(v,A)}
 const H=linearSpan(f,E.length);for(const w of W)H.add(E.map(e=>f.dot(w.v,e.v)));
 return {E,W,r:H.rank,F,R};
}
function rankAudit(f,A,b){
 const n=A.length;if(!n)return null;
 const {E,W:W0,r,F,R}=chainBases(f,A,b);if(r<2)return null;
 const k=E.length,l=W0.length,d=n-r,B=E.slice(),gens=E.slice(),added=[];
 let marked=0;const contains=v=>F.contains(v);
 while(B.length<n){
  let cand=null;
  outer:for(const u of B)for(const v of gens){let z=f.had(u.v,v.v);if(!contains(z)){cand={v:z,g:u.g+v.g};break outer}}
  if(cand){assert(F.add(cand.v));B.push(cand);continue}
  for(const u of B){let z=f.mv(A,u.v);if(!contains(z)){cand={v:z,g:u.g+1};break}}
  assert(cand,'reduced reachable incomplete');
  const old=B.length,j=old-k+1,t=k-r+j,blocks=new Map();
  for(let i=0;i<n;i++){let key=B.map(b=>b.v[i]).join(',');if(!blocks.has(key))blocks.set(key,[]);blocks.get(key).push(i)}
  assert(blocks.size===old,'old partition algebra dimension');
  const u=Array(n).fill(0);for(const a of blocks.values())for(const i of a)u[i]=cand.v[a[0]];
  assert(contains(u),'interpolant in old algebra');
  let diff=cand.v.map((x,i)=>f.sub(x,u[i])),support=diff.filter(Boolean).length,bound=n-old;
  assert(support<=bound&&BigInt(cand.g)<=caps(r,t)[1],'generator rank/cost');
  const g={...cand,u,diff,support,bound,t,uses:0,images:linearSpan(f,n)};
  added.push(g);gens.push(g);marked++;assert(F.add(cand.v));B.push(cand);
 }
 const [H,G]=caps(r,d);
 assert(B.every(x=>BigInt(x.g)<=H)&&gens.every(x=>BigInt(x.g)<=G),'forward grades');
 const W=W0.slice(),ops=[{apply:v=>f.rm(v,A),cost:1},...E.map(e=>({apply:v=>f.had(v,e.v),cost:e.g})),...added.map(g=>({apply:v=>f.had(v,g.v),cost:g.g,gen:g}))];
 let uses=0,repeats=0;
 while(W.length<n){
  let found=null;
  outer:for(let i=0;i<ops.length;i++)for(let w of W){
   const z=ops[i].apply(w.v);if(!R.contains(z)){found={i,op:ops[i],w,z};break outer}
  }
  assert(found,'reduced observable incomplete');
  let {i,op,w,z}=found;
  if(op.gen){
   const g=op.gen;assert(ops.slice(0,i).every(op=>W.every(w=>R.contains(op.apply(w.v)))),'priority closure');
   const old=f.had(w.v,g.u),diff=f.had(w.v,g.diff);
   assert(R.contains(old)&&!R.contains(diff)&&g.images.add(diff),'independent fixed range image');
   assert(R.add(z));assert(R.contains(diff),'difference retained');
   if(g.uses++)repeats++;uses++;assert(g.uses<=g.support&&g.uses<=g.bound,'rank charge');
  }else assert(R.add(z));
  W.push({v:z,g:w.g+op.cost});
 }
 let N=Math.max(...W.map(w=>w.g)),old=BigInt(r-1)+BigInt(d)*G,newN=BigInt(r-1+d*(n-1));
 for(let t=1;t<=d;t++)newN+=BigInt(d-t+1)*caps(r,t)[1];
 assert(BigInt(N)<=old&&BigInt(N)<=newN,'stump cost bound');
 let actual=l-1+(n-l)*(k-1)+added.reduce((s,g)=>s+g.bound*g.g,0);assert(N<=actual,'actual rank-charge cost');
 return {n,r,d,k,l,marked,uses,repeats,N};
}
let auditCt=0,markedCt=0,useCt=0,repeatCt=0,maxD=0,maxN=0,skip=0;
function accumulate(z){if(!z){skip++;return}auditCt++;markedCt+=z.marked;useCt+=z.uses;repeatCt+=z.repeats;maxD=Math.max(maxD,z.d);maxN=Math.max(maxN,z.N)}
for(let p of [2,3,5,7,11]){
 const f=F(p);
 for(let s=2;s<=9;s++)for(let type=0;type<4;type++)for(let rep=0;rep<20;rep++){
  let A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>type===0?rnd(p):j>i?0:type===1&&j===i?0:type===3&&j===i?1:rnd(p))),b=Array.from({length:s},()=>rnd(p));
  if(type===1&&rep%3===0)A[1+rnd(s-1)][0]=0;
  if(rep%4===0)b[s-1]=0;
  let R=reduce(f,A,b);accumulate(rankAudit(f,R.A,R.b));
 }
}
const randomCt=auditCt,randomSkip=skip;
for(let p of [101,103]){
 const f=F(p),conv=x=>{let a=Number((x[0]%BigInt(p)+BigInt(p))%BigInt(p)),b=Number(x[1]%BigInt(p));for(let j=1;j<p;j++)if(f.mul(b,j)===1)return f.mul(a,j);throw Error('mod denominator')};
 for(let L of [1,2,4])for(let ms of [[2],[3],[4],[3,3],[2,3,3],[3,3,3,3]])for(let k of [2,3,4]){
  const {A}=sharedSigned(L,ms,k)[0],n=A.length,X=A.map(r=>r.map(conv)),b=Array(n).fill(1),c=Array(n).fill(0);c[0]=1;c[L]=1;for(let i=n-k;i<n;i++)c[i]=1;
  for(let w of [b,c]){let R=reduce(f,X,w);accumulate(rankAudit(f,R.A,R.b))}
 }
}
text('Rank-charged stump generation: '+auditCt+' exact reduced finite-field tableaux (random '+randomCt+', structured '+(auditCt-randomCt)+', '+skip+' with rank<2 skipped); '+markedCt+' marked post-chain generators, '+useCt+' expensive row additions incl '+repeatCt+' repeated uses, max defect '+maxD+', max actual stump cost '+maxN+'. Every old partition dimension, interpolant membership, fixed-range independence/count and old/new grade caps passed.');

let capCt=0,improved=0,minWin=null,maxFactor=0;
for(let r=2;r<=21;r++){
 const h=[],g=[];let P=[[BigInt(r-1),BigInt(r-1)]];
 for(let d=0;d<=50;d++){
  h.push(P.reduce((z,[x,y])=>x>z?x:z,0n));g.push(P.reduce((z,[x,y])=>y>z?y:z,0n));
  let old=BigInt(d)*g[d],nw=BigInt(d*(r+d-1));for(let t=1;t<=d;t++)nw+=BigInt(d-t+1)*g[t];
  let D=BigInt(r)+h[d]+g[d]+(nw<old?nw:old);
  assert(D**3n<=16n**3n*BigInt(r+1)**3n*3n**BigInt(d),'16 alpha cap');
  assert(BigInt(r+d*(r+d-1))**3n<=8n*BigInt(r+1)**3n*3n**BigInt(d),'cheap cap');
  if(nw<old){improved++;if(minWin===null||d<minWin)minWin=d;maxFactor=Math.max(maxFactor,Number(BigInt(r)+h[d]+g[d]+old)/Number(D))}
  let Q=[];for(const[x,y]of P)Q.push([x+y,y],[x+1n,x+1n]);
  P=Q.filter(([x,y],i)=>!Q.some(([u,v],j)=>i!==j&&u>=x&&v>=y&&(u>x||v>y||j<i)));capCt++;
 }
}
text('Exact finite cutoff caps: '+capCt+' integer cases r2..21,d0..50, all cubic 16α and cheap-term bounds; new branch tighter in '+improved+' cases, earliest d='+minWin+', largest cutoff improvement '+maxFactor.toFixed(3)+'× on this grid.');

function filteredF(f,apply,n,output){
 const B=[],Q=[[0,Array(n).fill(1)]],S=linearSpan(f,n);let ct=0;
 while(Q.length){Q.sort((a,b)=>a[0]-b[0]);let[g,v]=Q.shift();ct++;if(!S.add(v))continue;B.push([g,v]);if(output(v))return {ord:g+1,rank:B.length};Q.push([g+1,apply(v)]);if(g)for(let[h,w]of B)if(h)Q.push([g+h,f.had(v,w)])}
 assert(ct<=1+n+n*(n+1)/2);return {ord:null,rank:B.length};
}
function bruteWeights(f,A,T){
 const V=[];for(const t of T){let v=Array(A.length).fill(1);for(const j of t.children)v=f.had(v,f.mv(A,V[j]));V.push(v)}return V;
}
const T=trees(7);
let pairCt=0,equiv=0,bruteCt=0,late=0;
for(let p of [2,3,5,7]){const f=F(p);for(let s=1;s<=6;s++)for(let rep=0;rep<30;rep++){
 const make=()=>({A:Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>rep%2===0&&j>=i?0:rnd(p))),b:Array.from({length:s},()=>rnd(p))});
 const a=make(),perm=Array.from({length:s},(_,i)=>s-1-i),b=rep%3===0?{A:perm.map(i=>perm.map(j=>a.A[i][j])),b:perm.map(i=>a.b[i])}:make();
 const diff=v=>f.sub(f.dot(a.b,v.slice(0,s)),f.dot(b.b,v.slice(s))),res=filteredF(f,v=>f.mv(a.A,v.slice(0,s)).concat(f.mv(b.A,v.slice(s))),2*s,diff);
 const Va=bruteWeights(f,a.A,T),Vb=bruteWeights(f,b.A,T);
 let j=T.findIndex((t,i)=>f.dot(a.b,Va[i])!==f.dot(b.b,Vb[i])),ord=j<0?null:T[j].ord;
 if(ord!==null){assert(res.ord===ord,'brute first order');bruteCt++}
 else{assert(res.ord===null||res.ord>7,'brute no difference');if(res.ord===null)equiv++;else late++}
 if(rep%3===0)assert(res.ord===null,'permutation equivalence');
 const r=Math.min(chainBases(f,a.A,a.b).r,chainBases(f,b.A,b.b).r);if(r>=2&&res.ord!==null){let d=s-r,[H,G]=caps(r,d);assert(BigInt(res.ord)<=BigInt(r)+H+BigInt(d+1)*G,'pair cutoff')}
 pairCt++;
}}
text('First-distinction algorithm independent exhaustive oracle: '+pairCt+' finite-field pairs, '+T.length+' rooted trees through order 7; '+bruteCt+' earliest differences matched, '+equiv+' equivalent, '+late+' beyond brute horizon. All intentional permutations equivalent.');

