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

const T=trees(8),objects=[];
for(const t of T)objects.push({...t,children:t.children.map(i=>objects[i])});
function mk(children){let ord=1+children.reduce((s,t)=>s+t.ord,0),gam=BigInt(ord);for(const t of children)gam*=t.gam;return {children,ord,gam}}
const stumps=[[[]]];
for(let k=1;k<=6;k++){
 const arr=[];
 for(const C of stumps[k-1])arr.push(C.concat([{kind:'E',cost:1}]));
 for(const u of objects)if(u.ord>=2&&u.ord-1<=k)for(const C of stumps[k-u.ord+1])arr.push(C.concat([{kind:'M',cost:u.ord-1,u}]));
 stumps.push(arr);
}
function kernel(C){
 let K=[O];
 for(const op of C.slice().reverse()){
  if(op.kind==='E'){let a=K.map((x,i)=>div(x,rat(i+1)));K=[sum(a),...a.map(neg)]}
  else {let c=rat(op.u.ord,op.u.gam);K=Array(op.cost).fill(Z).concat(K.map(x=>mul(x,c)))}
 }
 return K;
}
function coeffs(C,R){
 let K=kernel(C),lam=Array.from({length:R+1},(_,i)=>{
  let s=Z;for(let j=i;j<K.length;j++)s=add(s,mul(K[j],rat(fac(j)/fac(j-i))));return i%2?neg(s):s
 });
 let back=Array(R+1).fill(Z);
 for(let i=0;i<=R;i++)for(let j=0;j<=i;j++)back[j]=add(back[j],mul(lam[i],rat(j%2?-comb(i,j):comb(i,j),fac(i))));
 assert(back.every((x,j)=>eq(x,K[j]??Z)),'kernel basis');
 return {K,lam};
}
function complete(C,t){for(const op of C)t=op.kind==='E'?mk([t]):mk(t.children.concat(op.u.children));return t}
function denominatorsAllowed(q,p){let d=q[1],s=fac(p);while(d!==1n){let g=gcd(d,s);if(g===1n)return false;d/=g}return true}
let stumpCt=0,pairCt=0;
for(let R=0;R<=6;R++)for(const C of stumps[R]){
 let {K,lam}=coeffs(C,R);
 assert(K.length<=R+1&&lam.every(x=>denominatorsAllowed(x,R+1)),'localization');
 for(const t of objects.filter(t=>t.ord<=5)){
  let m=t.ord,w=rat(t.gam,complete(C,t).gam),pol=sum(K.map((x,j)=>mul(x,rat(m,m+j)))),chain=sum(lam.map((x,i)=>mul(x,rat(fac(m),fac(m+i)))));
  assert(eq(w,pol)&&eq(w,chain),'shape/kernel/chain equality');pairCt++;
 }
 stumpCt++;
}
text('Universal stump reduction: '+stumpCt+' complete operation words of cost≤6, '+pairCt+' actual completed-tree factorial/kernel/chain coefficient equalities, all localized denominators and monic kernel expansions.');

function detQ(A){A=A.map(r=>r.slice());let z=O;for(let i=0;i<A.length;i++){let j=A.findIndex((r,j)=>j>=i&&nz(r[i]));if(j<0)return Z;if(j!==i){[A[i],A[j]]=[A[j],A[i]];z=neg(z)}let a=A[i][i];z=mul(z,a);for(let j=i+1;j<A.length;j++){let c=div(A[j][i],a);A[j]=A[j].map((x,k)=>sub(x,mul(c,A[i][k])))}}return z}
let rect=0,ring=0;
for(let D=1;D<=20;D++)for(let R=0;D+R<=20;R++){
 let k=Math.min(D,R+1),S=spanQ(D),M=Array.from({length:R+1},(_,i)=>Array.from({length:D},(_,j)=>rat(fac(j+1),fac(j+1+i))));for(const row of M)S.add(row);
 assert(S.rank===k,'rectangle rank');
 let N=M.slice(0,k).map(r=>r.slice(0,k).map((x,j)=>mul(x,rat(fac(j+k),fac(j+1))))),v=1n;
 for(let i=1;i<=k;i++)for(let j=i+1;j<=k;j++)v*=BigInt(j-i);
 if((k*(k-1)/2)%2)v=-v;
 assert(eq(detQ(N),rat(v)),'monic Vandermonde');
 let H=Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>rat(1n,fac(i+j+1)))),det=detQ(H);
 assert(nz(det)&&denominatorsAllowed(det,D+R),'Hankel determinant localization');
 for(let mod of [23n*29n,29n*31n]){assert(gcd(det[0],mod)===1n&&gcd(det[1],mod)===1n,'unit minor over composite ring');ring++}
 rect++;
}
text('Rectangular rank: '+rect+' exact rational rectangles D+R≤20, normalized Vandermonde determinants and '+ring+' composite-ring unit chain minors.');

function extrap(p){
 let s=p*(p+1)/2,A=Array.from({length:s},()=>Array(s).fill(Z)),b=Array(s).fill(Z),start=0;
 for(let n=1;n<=p;n++){
  let w=rat((p-n)%2?-(BigInt(n)**BigInt(p-1)):BigInt(n)**BigInt(p-1),fac(n-1)*fac(p-n));
  for(let i=0;i<n;i++){for(let j=0;j<i;j++)A[start+i][start+j]=rat(1,n);b[start+i]=div(w,rat(n))}start+=n;
 }return {A,b};
}
function applyStump(A,C,v,V){for(let op of C)v=op.kind==='E'?mv(A,v):had(v,V[objects.indexOf(op.u)]);return v}
let actualCt=0,conditions=0,defects=0,restrictions=0,nontrivial=0,ranks=[];
for(let p=2;p<=8;p++){
 let {A,b}=extrap(p),s=A.length,Tp=T.filter(t=>t.ord<=p),V=treeWeights(A,Tp);
 for(let i=0;i<Tp.length;i++){assert(eq(mul(rat(Tp[i].gam),dot(b,V[i])),O),'exact extrapolation order');conditions++}
 let D=Math.floor((p+1)/2),R=p-D,E=[Array(s).fill(O)];for(let i=1;i<D;i++)E.push(mv(A,E.at(-1)));
 let W=spanQ(s),Q=spanQ(s),J=spanQ(s);for(let e of E)assert(J.add(e));
 for(let i=0;i<Tp.length&&Tp[i].ord<=D;i++){
  let t=Tp[i],v=V[i],q=v.map((x,j)=>sub(x,mul(rat(fac(t.ord),t.gam),E[t.ord-1][j])));
  W.add(v);Q.add(q);J.add(q);if(q.some(nz))nontrivial++;
  for(let c=0;c<=R;c++)for(let C of stumps[c]){
   let {lam}=coeffs(C,R),u=applyStump(A,C,q,V);assert(!nz(dot(b,u)),'shape defect annihilation');defects++;
   let chain=[],w=v;for(let j=0;j<=R;j++){chain.push(dot(b,w));w=mv(A,w)}
   assert(eq(dot(b,applyStump(A,C,v,V)),dot(lam,chain)),'actual stump restriction');restrictions++;
  }
 }
 assert(W.rank===D+Q.rank&&J.rank===W.rank,'direct sum rank');
 ranks.push([p,s,D,Q.rank]);actualCt++;
}
text('Actual exact rational RK checks: '+actualCt+' Euler-extrapolated orders 2..8, '+conditions+' all-tree order conditions, '+defects+' shape-defect annihilations, '+restrictions+' stump-row identities, '+nontrivial+' nonzero defect vectors. [order,stages,chain rank,defect rank] '+JSON.stringify(ranks)+'.');

