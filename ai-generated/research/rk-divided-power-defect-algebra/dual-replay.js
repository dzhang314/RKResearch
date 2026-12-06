const text=console.log;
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

function extrap(p){
 let s=p*(p+1)/2,A=Array.from({length:s},()=>Array(s).fill(Z)),b=Array(s).fill(Z),start=0;
 for(let n=1;n<=p;n++){
  let w=rat((p-n)%2?-(BigInt(n)**BigInt(p-1)):BigInt(n)**BigInt(p-1),fac(n-1)*fac(p-n));
  for(let i=0;i<n;i++){for(let j=0;j<i;j++)A[start+i][start+j]=rat(1,n);b[start+i]=div(w,rat(n))}start+=n;
 }return {A,b};
}

function clockShift(P){
 let Q=Array(P.length+1).fill(Z);
 for(let i=0;i<P.length;i++){Q[i]=add(Q[i],P[i]);Q[i+1]=sub(Q[i+1],mul(rat(i+1),P[i]))}
 return Q;
}
function chainPoly(C){
 let P=[O];
 for(const op of C.slice().reverse())if(op.kind==='E')P=[Z,...P];else{
  for(let j=0;j<op.cost;j++)P=clockShift(P);
  P=P.map(v=>mul(v,rat(op.u.ord,op.u.gam)));
 }
 return P;
}
let stumpCt=0,ringCt=0;
for(let R=0;R<=6;R++)for(const C of stumps[R]){
 let q=chainPoly(C),ref=coeffs(C,R).lam;
 assert(q.length<=R+1&&ref.every((x,i)=>eq(x,q[i]??Z)),'dual word coefficient transform');
 for(let M of [77n,143n]){
  // Only the second modulus has every denominator needed through cost 6;
  // 77 is valid here since fixed-tree forest denominators are at most 6!.
  const cast=x=>{let a=(x[0]%M+M)%M,b=x[1]%M;for(let j=1n;j<M;j++)if((b*j)%M===1n)return (a*j)%M;throw Error('nonunit')};
  assert(ref.every((x,i)=>cast(x)===cast(q[i]??Z)));ringCt++;
 }
 stumpCt++;
}
let binomCt=0,commCt=0;
for(let i=0;i<=30;i++)for(let k=0;k<=20;k++){
 let P=Array(i).fill(Z).concat([O]);for(let j=0;j<k;j++)P=clockShift(P);
 assert(P.every((x,j)=>j<i?!nz(x):eq(x,rat(((j-i)%2?-1n:1n)*comb(k,j-i)*fac(j)/fac(i)))),'binomial shift formula');binomCt++;
 let X=Array(i).fill(Z).concat([rat(3-2*i),rat(k-9)]),a=clockShift([Z,...X]),b=[Z,...clockShift(X)],rhs=[Z,Z,...X.map(neg)];
 assert(a.every((x,j)=>eq(sub(x,b[j]??Z),rhs[j]??Z)),'row operator commutator');commCt++;
}
text('Dual chain-stump coefficient recurrence: '+stumpCt+' exact words through cost 6 agree with independent kernel Taylor derivation, '+ringCt+' composite-ring coefficient transports, '+binomCt+' binomial powers and '+commCt+' commutator checks.');
let conditions=0,risingCt=0,clockCt=0,treeCt=0,baseCt=0;
for(let p=2;p<=8;p++){
 const{A,b}=extrap(p),T=trees(p),V=treeWeights(A,T),s=A.length,c=mv(A,Array(s).fill(O)),W=[b];
 for(let i=1;i<p;i++)W.push(A[0].map((_,j)=>dot(W.at(-1),A.map(r=>r[j]))));
 const L=(i,v)=>dot(W[i],v);
 for(let ti=0;ti<T.length;ti++){
  const t=T[ti],m=t.ord,v=V[ti].map(x=>mul(rat(t.gam,m),x));
  assert(eq(mul(rat(t.gam),L(0,V[ti])),O),'base order');conditions++;
  for(let i=0;i<=p-m;i++){assert(eq(mul(rat(fac(m+i)/fac(m-1)),L(i,v)),O),'normalized rising row');risingCt++}
  let cv=v.slice();
  for(let k=0;k<=p-m;k++){
   for(let i=0;i<=p-m-k;i++){
    let z=Z;for(let j=0;j<=k;j++)z=add(z,mul(rat((j%2?-1n:1n)*comb(k,j)*fac(i+j)/fac(i)),L(i+j,v)));
    assert(eq(z,L(i,cv)),'actual repeated clock shift');clockCt++;
    for(let ui=0;ui<T.length;ui++)if(T[ui].ord===k+1){
     let u=T[ui],Fu=rat(u.gam,u.ord);
     assert(eq(mul(Fu,L(i,had(v,V[ui]))),L(i,cv)),'actual tree multiplier reduction');treeCt++;
    }
   }
   cv=had(cv,c);
  }
 }
 baseCt++;
}
text('Actual order-p rational tableaux: '+baseCt+' extrapolation bases order 2..8, '+conditions+' rooted conditions, '+risingCt+' rising-chain reads, '+clockCt+' repeated clock-row and '+treeCt+' arbitrary-tree multiplication reductions.');
