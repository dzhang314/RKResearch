#!/usr/bin/env node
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
function filteredQ(apply,n,output){
 const S=spanQ(n),basis=[],pending=[[0,Array(n).fill(O)]];
 while(pending.length){pending.sort((a,b)=>a[0]-b[0]);let [g,v]=pending.shift();if(!S.add(v))continue;basis.push([g,v]);if(output&&nz(output(v)))return {order:g+1,rank:basis.length};pending.push([g+1,apply(v)]);if(g)for(const[h,w]of basis)if(h)pending.push([g+h,had(v,w)])}
 return {order:null,rank:basis.length};
}
function distributions(k,sharedZero){
 const d=2*k-1,raw=[];
 for(let i=0;i<=d;i++){let x=rat(i+1,2*k+1),w=rat(comb(d,i));if(sharedZero)w=div(w,x);raw.push({x,w,sign:i%2?1:-1})}
 const total=sum(raw.map(q=>q.w)),groups=[1,-1].map(s=>raw.filter(q=>q.sign===s));
 if(!sharedZero)return groups.map(q=>{let mass=sum(q.map(t=>t.w));return q.map(t=>[t.x,div(t.w,mass)])});
 return {groups,total};
}
function sharedFamily(L,k){
 const{groups,total}=distributions(k,true),W=rat(1,L===1?1:2),eps=div(W,mul(rat(2),total));
 return groups.map(q=>{
  let s=L+k,A=Array.from({length:s},()=>Array(s).fill(Z)),b=[];
  for(let i=1;i<L;i++)A[i][i-1]=O;
  for(let i=0;i<L-1;i++)b.push(div(sub(O,W),rat(L-1)));
  let tail=q.map(t=>mul(eps,t.w));b.push(sub(W,sum(tail)),...tail);
  for(let i=0;i<k;i++){const x=q[i].x;A[L+i][L-1]=x;if(L>1)A[L+i][L-2]=sub(O,x)}
  assert(eq(sum(b),O)&&b.every(x=>x[0]>0n)&&A.every(r=>r.every(x=>x[0]>=0n)),'positivity');
  return {A,b};
 });
}
function polynomial(A,b){let v=Array(A.length).fill(O),c=[];for(let i=0;i<A.length;i++){c.push(dot(b,v));v=mv(A,v)}assert(v.every(x=>!nz(x)));return c}
let sharedCt=0,largest=0;
for(let L=1;L<=8;L++)for(let k=2;k<=5;k++){
 const[{A,b},{A:B,b:c}]=sharedFamily(L,k),s=A.length,r=L+1,expected=2*k*L+1,p=polynomial(A,b),q=polynomial(B,c);
 assert(p.every((v,i)=>eq(v,q[i]))&&nz(p[r-1])&&p.slice(r).every(x=>!nz(x)),'common R');
 let ret=filteredQ(v=>mv(A,v.slice(0,s)).concat(mv(B,v.slice(s))),2*s,v=>sub(dot(b,v.slice(0,s)),dot(c,v.slice(s))));
 assert(ret.order===expected,'first differing grade '+L+' '+k+' '+ret.order+' '+expected);
 assert(filteredQ(v=>mv(A,v),s).rank===s&&filteredQ(v=>mv(B,v),s).rank===s,'minimal reachability');
 let av=Array(s).fill(O),bv=Array(s).fill(O);for(let i=0;i<L;i++){av=mv(A,av);bv=mv(B,bv)}
 let delta=sub(dot(b,av.map(x=>pow(x,2*k))),dot(c,bv.map(x=>pow(x,2*k))));assert(nz(delta),'witness');
 sharedCt++;largest=Math.max(largest,expected);
}
text('Shared zero-atom positive rational constructions: '+sharedCt+' exact grade-filtration cases L1..8,k2..5, largest first difference '+largest+'; k2 attains 4r-3.');
let diagCt=0;
for(let s=2;s<=12;s++){
 let [P,N]=distributions(s,false),mom=(a,k)=>sum(a.map(([x,w])=>mul(w,pow(x,k))));
 for(let k=0;k<2*s-1;k++)assert(eq(mom(P,k),mom(N,k)));
 assert(nz(sub(mom(P,2*s-1),mom(N,2*s-1))));
 for(const a of [P,N]){
  let H=spanQ(s);
  for(let i=0;i<s;i++)assert(H.add(Array.from({length:s},(_,j)=>mom(a,i+j))),'Hankel rank');
 }
 diagCt++;
}
text('Implicit diagonal positive rational sharp cutoff 2s: '+diagCt+' exact moment/Hankel cases s2..12.');

let seed=314159>>>0;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
function F(p){
 const mod=x=>((x%p)+p)%p,add=(a,b)=>mod(a+b),mul=(a,b)=>mod(a*b),sub=(a,b)=>mod(a-b),inv=a=>{for(let j=1;j<p;j++)if(mod(a*j)===1)return j;throw Error('no unit')};
 const dot=(a,b)=>mod(a.reduce((z,x,i)=>z+x*b[i],0)),mv=(A,v)=>A.map(r=>dot(r,v)),rm=(v,A)=>A[0].map((x,j)=>dot(v,A.map(r=>r[j]))),had=(a,b)=>a.map((x,i)=>mod(x*b[i]));
 function span(n){let rows=new Map();return {add(v){v=v.slice();for(let i=0;i<n;i++){if(v[i]===0)continue;if(rows.has(i)){let c=v[i],r=rows.get(i);v=v.map((x,j)=>sub(x,mul(c,r[j])))}else{let c=inv(v[i]);rows.set(i,v.map(x=>mul(x,c)));return true}}return false},get rank(){return rows.size}}}
 function closure(apply,n,output){let B=[],S=span(n),queue=[Array(n).fill(1)];for(let ptr=0;ptr<queue.length;ptr++){let v=queue[ptr];if(!S.add(v))continue;B.push(v);if(output)assert(output(v)===0,'paired difference');queue.push(apply(v));for(const w of B)queue.push(had(v,w))}return B}
 function solve(A,y){A=A.map((r,i)=>r.concat([y[i]]));let n=A.length;for(let i=0;i<n;i++){let k=A.findIndex((r,j)=>j>=i&&r[i]);assert(k>=i,'singular');[A[i],A[k]]=[A[k],A[i]];let v=inv(A[i][i]);A[i]=A[i].map(x=>mul(x,v));for(let j=0;j<n;j++)if(j!==i&&A[j][i]){let c=A[j][i];A[j]=A[j].map((x,k)=>sub(x,mul(c,A[i][k])))}}return A.map(r=>r[n])}
 return {p,mod,dot,mv,rm,had,span,closure,solve,mul,sub};
}
function randomDefect(f,r){
 const s=r+1;
 for(let attempt=0;attempt<10000;attempt++){
  let A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>j<i?rnd(f.p):0)),b=Array.from({length:s},()=>rnd(f.p));
  A[rnd(r)+1].fill(0,0,0); // no-op, select explicit zero below next
  let k=1+rnd(r);A[k][k-1]=0;b[s-1]=1+rnd(f.p-1);
  let E=[Array(s).fill(1)];for(let i=1;i<=r;i++)E.push(f.mv(A,E.at(-1)));
  if(!f.dot(b,E[r-1])||E[r].some(Boolean))continue;
  let H=Array.from({length:r},(_,i)=>Array.from({length:r},(_,j)=>i+j<r?f.dot(b,E[i+j]):0));
  let W=[b];for(let i=1;i<r;i++)W.push(f.rm(W.at(-1),A));
  let tuple=Array.from({length:s},(_,i)=>E.slice(1,r).map(v=>v[i])),height=tuple.map(t=>{for(let j=r-1;j>=1;j--)if(t[j-1])return j;return 0});
  let hist=Array(r).fill(0);height.forEach(j=>hist[j]++);assert(hist.every(v=>v>=1&&v<=2),'height distribution');
  let z=1;while(z<r&&E[z][z])z++;
  for(let j=0;j<r;j++)assert(height[j<z?j:j+1]===j,'pivot height');
  assert(height[z]<z,'extra height');
  for(let i=0;i<s;i++){
   let coef=f.solve(H,W.map(w=>w[i])),project=Array(s).fill(0).map((_,j)=>f.dot(coef,E.slice(0,r).map(v=>v[j])));
   assert(f.mv(A,project).every((x,j)=>x===A[j][i]),'A P = A');
  }
  return {A,b,E,W,tuple,height};
 }
 throw Error('sampling failed p'+f.p+' r'+r);
}
let pairs=0,isolators=0;
for(const p of [2,3,5,7,11]){const f=F(p);for(let r=2;r<=7;r++)for(let rep=0;rep<15;rep++){
 let a=randomDefect(f,r),b=randomDefect(f,r);
 for(let ell=0;ell<r;ell++){
  let nodes=new Map();
  for(const x of [a,b])for(let i=0;i<x.A.length;i++)if(x.W[ell][i]){
   assert(i<=r-ell,'row support');let key=x.tuple[i].join(',');nodes.set(key,{t:x.tuple[i],h:x.height[i]});
  }
  const all=[...nodes.values()];
  for(let j=1;j<r;j++){
   let P=all.filter(x=>x.h===j);assert(P.length<=4);
   for(const x of P){
    let factors=[];
    for(const y of P)if(y!==x){let k=x.t.findIndex((z,i)=>z!==y.t[i]);assert(k>=0&&k<j);factors.push([k,y.t[k]])}
    let degree=j+factors.reduce((s,[k])=>s+k+1,0);assert(degree+ell<=4*r-4,'degree guard');
    let ev=u=>factors.reduce((z,[k,v])=>f.mul(z,f.sub(u.t[k],v)),u.t[j-1]);
    assert(ev(x)!==0&&all.filter(y=>y!==x&&y.h<=j).every(y=>ev(y)===0),'isolation');isolators++;
   }
  }
 }
 pairs++;
}}
text('Finite-field defect-one height/projection/interpolation audits: '+pairs+' pairs, '+isolators+' exact isolators, fields F2,F3,F5,F7,F11, r2..7.');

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
function hankelRank(f,A,b){
 const n=A.length,U=f.closure(v=>f.mv(A,v),n),B=[],S=f.span(U.length),queue=[b];
 for(let i=0;i<queue.length;i++){
  let w=queue[i],z=U.map(v=>f.dot(w,v));if(!S.add(z))continue;B.push(w);queue.push(f.rm(w,A));for(const v of U)queue.push(f.had(w,v));
 }
 return S.rank;
}
let redCt=0,deleted=0,merged=0;
for(const p of [2,3,5,7]){let f=F(p);for(let s=1;s<=8;s++)for(let type=0;type<4;type++)for(let rep=0;rep<12;rep++){
 let A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>type===0?rnd(p):j>i?0:type===1&&j===i?0:type===3&&j===i?1:rnd(p))),b=Array.from({length:s},()=>rnd(p));
 // Some deliberate duplicates and dead tails.
 if(rep%3===0&&s>1){A[s-1]=A[s-2].slice();if(type===3)A[s-1][s-1]=1} // class may still be strict SDIRK, duplicate row adjustment as needed
 if(rep%4===0)b[s-1]=0;
 let R=reduce(f,A,b),m=R.A.length;assert(hankelRank(f,A,b)===m,'rank minimality');if(m<s)deleted++;if(R.blocks<s)merged++;
 if(type>0){for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)assert(R.A[i][j]===0,'triangular preservation');if(type===1)assert(R.A.every((r,i)=>r[i]===0),'explicit');if(type===3)assert(R.A.every((r,i)=>r[i]===1),'common diagonal')}
 if(m){f.closure(v=>f.mv(A,v.slice(0,s)).concat(f.mv(R.A,v.slice(s))),s+m,v=>f.sub(f.dot(b,v.slice(0,s)),f.dot(R.b,v.slice(s))))}
 else {for(const v of f.closure(v=>f.mv(A,v),s))assert(f.dot(b,v)===0)}
 redCt++;
}}
text('Canonical partition/dead-stage reduction exact audits: '+redCt+' tableaux, '+deleted+' reduced, '+merged+' stage-merged, all Hankel rank and full paired equivalence/structure checks.');

function caps(r,d){
 let P=[[BigInt(r-1),BigInt(r-1)]];
 for(let i=0;i<d;i++){
  let Q=[];for(const[h,g]of P)Q.push([h+g,g],[h+1n,h+1n]);
  Q=Q.filter(([h,g],i)=>!Q.some(([x,y],j)=>j!==i&&x>=h&&y>=g&&(x>h||y>g||j<i)));
  P=Q;
 }
 return [P.reduce((m,[h,g])=>h>m?h:m,0n),P.reduce((m,[h,g])=>g>m?g:m,0n)];
}
let capCt=0;
for(let r=2;r<=21;r++)for(let d=0;d<=30;d++){
 let[H,G]=caps(r,d),r0=BigInt(r+1);assert((G+2n)**3n<=3n**BigInt(d)*r0**3n,'G cube guard');assert((H+2n)**3n<=3n**BigInt(d+1)*r0**3n,'H cube guard');capCt++;
}
text('Exact integer-break grade cap audits: '+capCt+' r2..21,d0..30, both cubed base-3 inequalities.');
function widthFamily(L,ms,tail){
 const k=tail.length,s=L+ms.reduce((z,m)=>z+m+1,0)+k,A=Array.from({length:s},()=>Array(s).fill(Z));let starts=[L];for(let m of ms)starts.push(starts.at(-1)+m+1);
 for(let i=1;i<L;i++)A[i][i-1]=O;
 for(let l=0;l<=ms.length;l++){
  const xs=l<ms.length?Array.from({length:ms[l]+1},(_,j)=>rat(j)):tail.map(q=>q[0]),maxX=l<ms.length?ms[l]:1,baseline=rat(maxX+1);
  for(let j=0;j<xs.length;j++){
   const x=xs[j],i=starts[l]+j;A[i][0]=rat(10000*(l+1));
   if(!l){
    if(L===1)A[i][0]=add(A[i][0],add(baseline,x));
    else{A[i][L-1]=add(A[i][L-1],add(baseline,x));A[i][L-2]=add(A[i][L-2],sub(baseline,x))}
   }else{
    const m=ms[l-1],C=rat(1n+BigInt(maxX+1)*comb(m,Math.floor(m/2)));
    for(let a=0;a<=m;a++){let q=rat((m-a)%2?-comb(m,a):comb(m,a));A[i][starts[l-1]+a]=add(C,mul(x,q))}
   }
  }
 }
 let b=Array(starts.at(-1)).fill(rat(1,2*starts.at(-1))).concat(tail.map(q=>div(q[1],rat(2))));
 assert(eq(sum(b),O)&&b.every(x=>x[0]>0n)&&A.every(r=>r.every(x=>x[0]>=0n)));
 return {A,b};
}
let widthsCt=0,maxOrder=0;
for(let L of [1,2,4])for(let ms of [[2],[3],[4],[3,3],[2,3],[3,2,3],[3,3,3]])for(let k of [2,3,4]){
 let[P,N]=distributions(k,false),a=widthFamily(L,ms,P),b=widthFamily(L,ms,N),s=a.A.length,r=L+ms.length+1,d=s-r,g=L;
 let v=Array(s).fill(O),w=Array(s).fill(O);for(let i=0;i<L;i++){v=mv(a.A,v);w=mv(b.A,w)}
 for(let m of ms){v=mv(a.A,v.map(x=>pow(x,m)));w=mv(b.A,w.map(x=>pow(x,m)));g=m*g+1}
 let order=(2*k-1)*g+1;
 let p=polynomial(a.A,a.b),q=polynomial(b.A,b.b);
 assert(p.every((x,i)=>eq(x,q[i]))&&nz(p[r-1])&&p.slice(r).every(x=>!nz(x)),'common degree');
 let wdiff=sub(dot(a.b,v.map(x=>pow(x,2*k-1))),dot(b.b,w.map(x=>pow(x,2*k-1))));assert(nz(wdiff),'witness');
 let f=filteredQ(v=>mv(a.A,v.slice(0,s)).concat(mv(b.A,v.slice(s))),2*s,v=>sub(dot(a.b,v.slice(0,s)),dot(b.b,v.slice(s))));
 assert(f.order===order,'exact first '+ms+' '+L+' '+k+' '+f.order+' '+order);
 assert(filteredQ(v=>mv(a.A,v),s).rank===s&&filteredQ(v=>mv(b.A,v),s).rank===s,'minimal');
 const[H,G]=caps(r,d);assert(BigInt(order)<=BigInt(r)+H+BigInt(d+1)*G,'upper');
 widthsCt++;maxOrder=Math.max(maxOrder,order);
}
text('Higher finite-difference positive rational amplification cases: '+widthsCt+' exact first-difference closures, width3/4/5 and mixed, max order '+maxOrder+', all common R and full reachable rank.');

function strictFamily(s,gamma=rat(2),d=rat(1)){
 let n=s-1,v=Array.from({length:s},(_,i)=>rat(i%2?-comb(n,i):comb(n,i))),D=sum(v.map(x=>mul(x,x))),b=v.map(x=>div(mul(x,x),D)),u=v.map(x=>div(d,x));
 let A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>i===j?gamma:i>j?neg(mul(u[i],v[j])):Z));
 let B=Array.from({length:s},(_,i)=>Array.from({length:s},(_,j)=>i===j?add(gamma,d):i<j?mul(u[i],v[j]):Z));
 assert(A.every((r,i)=>r.every((x,j)=>eq(sub(B[i][j],x),mul(u[i],v[j])))),'rank-one');
 return {A,B,b,v,u,D};
}
function falling(i,m){let z=1n;for(let k=0;k<m;k++)z*=BigInt(i-k);return rat(z)}
let strictCt=0,adjCt=0;
for(let s=2;s<=14;s++)for(const d of [rat(1),rat(2,3)]){
 let gamma=rat(2),n=s-1,{A,B,b,v,u,D}=strictFamily(s,gamma,d);
 const star=(X,p)=>Array.from({length:s},(_,i)=>div(dot(X.map(r=>r[i]),had(b,p)),b[i]));
 for(let m=0;m<n;m++){
  let p=Array.from({length:s},(_,i)=>falling(i,m)),z=Array.from({length:s},(_,i)=>falling(i,m+1)),a=mv(A,p),w=mv(B,p),aa=star(A,p),bb=star(B,p);
  assert(a.every((x,i)=>eq(x,w[i])&&eq(x,add(mul(gamma,p[i]),div(mul(d,z[i]),rat(n-m))))),'forward polynomial');
  assert(aa.every((x,i)=>eq(x,bb[i])&&eq(x,sub(mul(add(gamma,d),p[i]),div(mul(d,z[i]),rat(n-m))))),'adjoint polynomial');adjCt++;
 }
 let f=filteredQ(x=>mv(A,x.slice(0,s)).concat(mv(B,x.slice(s))),2*s,x=>sub(dot(b,x.slice(s)),dot(b,x.slice(0,s))));
 assert(f.order===2*s,'strict cutoff '+s+' '+f.order);
 let a=Array(s).fill(O),w=Array(s).fill(O);for(let i=0;i<2*n+1;i++){a=mv(A,a);w=mv(B,w)}
 let dd=pow(d,2*n+1);if(n%2)dd=neg(dd);assert(eq(sub(dot(b,w),dot(b,a)),div(dd,D)),'tall contrast');
 strictCt++;
}
text('Strict SDIRK unknown-diagonal sharp cutoff 2s: '+strictCt+' exact rational full tree-filter cases s2..14, '+adjCt+' forward/weighted-adjoint polynomial identities.');
let shiftCt=0;
for(let L=1;L<=5;L++)for(let k=2;k<=4;k++){
 let [a,b]=sharedFamily(L,k),s=a.A.length;const shift=X=>X.map((r,i)=>r.map((x,j)=>i===j?add(x,rat(3,2)):x));
 let A=shift(a.A),B=shift(b.A),f=filteredQ(v=>mv(A,v.slice(0,s)).concat(mv(B,v.slice(s))),2*s,v=>sub(dot(a.b,v.slice(0,s)),dot(b.b,v.slice(s))));
 assert(f.order===2*k*L+1);shiftCt++;
}
text('Common-diagonal shifted positive rational cases: '+shiftCt+' exact preservation of all first-difference orders.');
