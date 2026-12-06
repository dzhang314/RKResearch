const text=console.log;
const assert=(p,m='assertion failed')=>{if(!p)throw Error(m)};
const fact=[1n];function fac(n){while(fact.length<=n)fact.push(fact.at(-1)*BigInt(fact.length));return fact[n]}
const B=(n,k)=>k<0||k>n?0n:fac(n)/(fac(k)*fac(n-k));
let seed=1812026;const rng=M=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%M};
function op(M){
 const mod=x=>{let y=x%M;return y<0?y+M:y};
 const g=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a};
 const inv=a=>{let t=0,u=1,b=M;a=mod(a);while(a){let q=Math.floor(b/a);[b,a]=[a,b-q*a];[t,u]=[u,t-q*u]}assert(b===1,'nonunit');return mod(t)};
 const mul=(a,b)=>mod(a*b),add=(a,b)=>mod(a+b),
  dot=(x,y)=>x.reduce((a,v,i)=>add(a,mul(v,y[i])),0),
  mv=(A,x)=>A.map(r=>dot(r,x)),had=(x,y)=>x.map((v,i)=>mul(v,y[i])),
  scale=(k,x)=>x.map(v=>mul(k,v)),vadd=(x,y)=>x.map((v,i)=>add(v,y[i])),
  vsub=(x,y)=>x.map((v,i)=>mod(v-y[i])),power=(x,k)=>x.map(v=>{let u=1;for(let j=0;j<k;j++)u=mul(u,v);return u}),
  pmul=(P,Q)=>{let H=Array(P.length+Q.length-1).fill(0);P.forEach((x,i)=>Q.forEach((y,j)=>H[i+j]=add(H[i+j],mul(x,y))));return H},
  peval=(P,x)=>P.reduceRight((a,b)=>add(mul(a,x),b),0),
  intp=P=>[0,...P.map((a,j)=>mul(a,inv(j+1)))];
 return {M,mod,g,inv,mul,add,dot,mv,had,scale,vadd,vsub,power,pmul,peval,intp,unit:a=>g(mod(a),M)===1,ofN:a=>Number(a%BigInt(M))};
}
function treeList(max){
 let T=[{ord:1,ch:[],gam:1n}];
 for(let n=2;n<=max;n++){
  let lim=T.length;
  const rec=(rem,lo,chs,gam)=>{
   if(!rem){T.push({ord:n,ch:chs.slice(),gam:BigInt(n)*gam});return}
   for(let i=lo;i<lim&&T[i].ord<=rem;i++){chs.push(i);rec(rem-T[i].ord,i,chs,gam*T[i].gam);chs.pop()}
  };rec(n-1,0,[],1n);
 }return T;
}
const T=treeList(11);
function values(A,T,O,d){
 let s=A.length,one=Array(s).fill(1),e=[one],v=[],Av=[];
 for(let j=0;j<d;j++)e.push(O.mv(A,e.at(-1)));
 for(let t of T){if(t.ord>d+1)break;let w=one.slice();for(let i of t.ch)w=O.had(w,Av[i]);v.push(w);Av.push(O.mv(A,w))}
 return {e,v,one};
}
// Independent exact finite-module closure uses a snapshot of old elements for each cyclic enlargement.
const isPrime=x=>{if(x<2)return false;for(let i=2;i*i<=x;i++)if(x%i===0)return false;return true};
function collocation(xs,O){
 let L=xs.map((x,i)=>{let P=[1],d=1;for(let j=0;j<xs.length;j++)if(j!==i){P=O.pmul(P,[O.mod(-xs[j]),1]);d=O.mul(d,O.mod(x-xs[j]))}return O.intp(O.scale(O.inv(d),P))});
 return {A:xs.map(x=>L.map(P=>O.peval(P,x))),b:L.map(P=>O.peval(P,1))};
}

function jac(n,eps){return Array.from({length:n+1},(_,k)=>(-1n)**BigInt(n-k)*B(n,k)*B(n+k+eps,n))}
const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
const rat=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);assert(d!==0n);if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]};
const Z=rat(0),I=rat(1),rq=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),ra=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),rn=a=>[-a[0],a[1]],rs=(a,b)=>ra(a,rn(b)),rm=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),req=(a,b)=>a[0]===b[0]&&a[1]===b[1],rabs=a=>a[0]<0n?rn(a):a,sign=a=>a[0]<0n?-1:a[0]>0n?1:0;
const pt=P=>{P=P.slice();while(P.length&&P.at(-1)[0]===0n)P.pop();return P};
const ev=(P,x)=>P.reduceRight((a,b)=>ra(rm(a,x),b),Z);
function prem(P,Q){
 P=pt(P);while(P.length>=Q.length&&P.length){let k=P.length-Q.length,c=rq(P.at(-1),Q.at(-1));for(let j=0;j<Q.length;j++)P[j+k]=rs(P[j+k],rm(c,Q[j]));P=pt(P)}return P
}
function variation(T,x){let V=T.map(P=>sign(ev(P,x))).filter(x=>x!==0),n=0;for(let i=1;i<V.length;i++)n+=V[i]!==V[i-1];return n}
function sturm(P){
 let Q=P.map(x=>rat(x)),D=P.slice(1).map((x,i)=>rat(x*BigInt(i+1))),T=[Q];if(D.length)T.push(D);
 while(D.length){let R=prem(Q,D).map(rn);if(!R.length)break;T.push(R);Q=D;D=R}return T
}
function divisors(x){
 let D=[1n];for(let p=2;p<=100;p++)if(isPrime(p)){let pp=BigInt(p),k=0;while(x%pp===0n){x/=pp;k++}let old=D.slice();for(let j=1;j<=k;j++)for(let a of old)D.push(a*pp**BigInt(j))}
 assert(x===1n,'binomial prime support');return D;
}
let polyct=0,orthct=0,stct=0,refct=0,ratct=0,rows=[];
for(let m=1;m<=32;m++)for(let eps of [0,1]){
 let n=m-eps,D=2*m-eps,P=jac(n,eps);
 assert(P[n]===B(D,n)&&P[0]===(-1n)**BigInt(n)*B(n+eps,n),'endpoint coefficients');polyct++;
 for(let k=0;k<n;k++){
  let t=P.reduce((a,b,j)=>a+b*(fac(D)/BigInt(j+k+eps+1)),0n);assert(t===0n,'orthogonality');orthct++;
 }
 if(!eps)for(let i=0;i<=n;i++){
  let q=P.slice(i).reduce((a,b,j)=>a+b*B(i+j,i),0n)*(-1n)**BigInt(i);
  assert(q===P[i]*(-1n)**BigInt(n),'reflection');refct++;
 }
 if(eps){
  let Q=sturm(P),v0=variation(Q,Z),v1=variation(Q,I),vh=variation(Q,rat(1,2));
  assert(v0-v1===n&&vh-v1===Math.floor(m/2),'Radau exact location count');stct++;
 }
 if(m<=20){
  let roots=[];
  for(let u of divisors(P[0]<0n?-P[0]:P[0]))for(let v of divisors(P[n]))if(u<v&&gcd(u,v)===1n){
   ratct++;
   if(P.reduce((a,b,k)=>a+b*u**BigInt(k)*v**BigInt(n-k),0n)===0n)roots.push(String(u)+'/'+String(v));
  }
  if(!eps)assert(roots.length===(m%2)&&(!roots.length||roots[0]==='1/2'),'Gauss rational roots');
  else assert((roots.length===n)===(m<=2),'Radau non-splitting');
  rows.push([m,eps,roots]);
 }
}
text('Integer orthogonal polynomials: '+polyct+' Gauss/Radau cases through 32 clocks, '+orthct+' exact moment orthogonalities, '+refct+' reflection coefficients, '+stct+' exact Sturm right-half counts. '+ratct+' finite rational-root candidates through 20 clocks.');
text('Nonempty rational-root lists [m,zero,roots]: '+JSON.stringify(rows.filter(r=>r[2].length))+'.');

function splitNodes(m,eps){
 let n=m-eps,J=jac(n,eps);
 for(let p=2*m+3;p<=5000;p++)if(isPrime(p)){
  let O=op(p),P=J.map(x=>O.mod(Number(x%BigInt(p)))),xs=[];
  for(let j=1;j<p;j++)if(O.peval(P,j)===0)xs.push(j);
  if(xs.length===n)return {p,xs,J};
 }throw Error('no split prime '+m+' '+eps)
}
function unroll(A,b,c,D,O,gamma,compact){
 let m=c.length,rows=[gamma?[[0,gamma]]:[]],prev=Array(m).fill(0),levels=[prev.slice()],cl=[gamma];
 for(let k=1;k<D;k++){
  let next=[];
  for(let i=0;i<m;i++){
   if(compact&&c[i]===0){next.push(0);continue}
   let ix=rows.length,R=new Map();
   for(let j=0;j<m;j++){let a=O.mod(A[i][j]-(i===j?gamma:0)),v=prev[j];R.set(v,O.add(R.get(v)||0,a))}
   if(gamma)R.set(ix,gamma);let row=[...R].filter(([,a])=>a!==0);
   assert(row.every(([j,a])=>j<ix||(j===ix&&a===gamma)),'causal structure');
   assert(row.reduce((s,[j,a])=>O.add(s,a),0)===c[i],'clock row sum');
   rows.push(row);cl.push(c[i]);next.push(ix);
  }
  prev=next;levels.push(prev.slice());
 }
 let w=Array(rows.length).fill(0);for(let i=0;i<m;i++)w[prev[i]]=O.add(w[prev[i]],b[i]);
 assert(new Set(cl).size===m&&c.every(x=>cl.includes(x)),'clock set exact');
 assert(rows.length===1+(compact?m-1:m)*(D-1),'stage count');
 return {rows,b:w,levels,cl};
}
function treeSparse(rows,O,d){
 let one=Array(rows.length).fill(1),v=[],Av=[];
 for(let t of T){if(t.ord>d+1)break;let w=one.slice();for(let i of t.ch)w=O.had(w,Av[i]);v.push(w);
  Av.push(rows.map(row=>row.reduce((a,[j,z])=>O.add(a,O.mul(z,w[j])),0)))}
 return v;
}
let uc=0,up=0,uf=0,sat=0,checks=0,profiles=0,fibers=0,construct=[];
for(let m=1;m<=5;m++)for(let eps of [0,1]){
 let {p,xs,J}=splitNodes(m,eps),D=2*m-eps,n=m-eps;
 for(let exp of [1,2]){
  let O=op(p**exp),P=J.map(x=>O.mod(Number(x%BigInt(O.M)))),c=xs.slice();
  if(exp===2)c=xs.map(x=>{
   let f=O.peval(P,x);assert(f%p===0);let deriv=P.slice(1).map((a,j)=>O.mul(a,j+1)),Q=op(p),k=Q.mul(Q.mod(-f/p),Q.inv(Q.mod(O.peval(deriv,x))));
   let u=x+p*k;assert(O.peval(P,u)===0,'Hensel');return u});
  if(eps)c.unshift(0);
  let {A,b}=collocation(c,O);
  for(let i=0;i<m;i++){assert(O.unit(b[i]),'aggregate unit');for(let j=i+1;j<m;j++)assert(O.unit(c[i]-c[j]),'clock differences unit')}
  let arows=A.map(r=>r.flatMap((z,j)=>z?[[j,z]]:[])),v=treeSparse(arows,O,D-1);
  for(let i=0;i<v.length;i++)assert(O.mul(O.ofN(T[i].gam),O.dot(b,v[i]))===1,'collocation order');
  sat++;
  // One instance of each permitted restricted class. SDIRK uses the first
  // nonzero clock as its common diagonal; ERK shares all zero-clock rows.
  let cases=[];if(eps)cases.push([0,true,'ERK']);if(n)cases.push([c[eps],false,'SDIRK']);
  for(let [gamma,compact,label] of cases){
   let X=unroll(A,b,c,D,O,gamma,compact),w=treeSparse(X.rows,O,D-1);
   if(label==='SDIRK'){assert(X.rows.every((r,i)=>r.some(([j,z])=>i===j&&z===gamma)),'common nonzero diagonal')}
   else assert(X.rows.every((r,i)=>r.every(([j])=>j<i)),'strictly lower');
   for(let i=0;i<w.length;i++){
    let t=T[i],g=t.ord-1;
    assert(O.mul(O.ofN(t.gam),O.dot(X.b,w[i]))===1,'unrolled order');checks++;
    for(let k=g;k<D;k++)for(let j=0;j<m;j++){assert(w[i][X.levels[k][j]]===v[i][j],'level tree profile');profiles++}
    if(g<=m-eps){
     // Compare the raw shape vector against each separate clock aggregate.
     // The collocation stage profile through m is its exact monomial.
     let coeff=O.ofN(fac(t.ord)/t.gam);
     let chain=Array(X.rows.length).fill(1);
     for(let k=0;k<g;k++)chain=X.rows.map(r=>r.reduce((s,[j,z])=>O.add(s,O.mul(z,chain[j])),0));
     let d=O.vsub(w[i],O.scale(coeff,chain));
     for(let x of c){let a=0;for(let j=0;j<d.length;j++)if(X.cl[j]===x)a=O.add(a,O.mul(X.b[j],d[j]));assert(!a,'fiber defect');fibers++}
    }
   }
   assert(O.mul(D+1,O.dot(X.b,O.power(X.cl,D)))!==1,'next bush fails');
   construct.push([m,eps,p,exp,label,X.rows.length,D]);uc++;if(label==='ERK')up++;else uf++;
  }
 }
}
text('Split-node constructors: '+sat+' exact collocation bases, '+uc+' restricted tableaux ('+up+' ERK, '+uf+' strict SDIRK), '+checks+' exact tree-order conditions, '+profiles+' intermediate-level tree-vector equalities, '+fibers+' per-clock raw-defect reads. Every next bush fails.');
text('Rows [m,zero,prime,ring exponent,class,stages,order]: '+JSON.stringify(construct)+'.');

let robustness=0;
for(let k=1;k<=12;k++){
 let t=rat(1,10n**BigInt(k)),big=rq(I,rm(t,t));
 // Exact moments with unbounded cancelling individual output weights.
 let c=ra(rat(1,2),t),b=[ra(I,big),rn(big)];
 assert(req(ra(b[0],b[1]),I)&&req(rs(rm(rat(2),rm(c,ra(b[0],b[1]))),I),rm(rat(2),t)),'Gauss perturbation');robustness++;
 c=ra(rat(2,3),t);let beta=rq(I,rm(rat(2),c)),v=[rs(I,beta),ra(beta,big),rn(big)];
 let total=ra(ra(v[0],v[1]),v[2]),m1=rm(c,ra(v[1],v[2])),m2=rm(c,m1);
 assert(req(total,I)&&req(m1,rat(1,2))&&req(rs(rm(rat(3),m2),I),rm(rat(3,2),t)),'Radau perturbation');robustness++;
}
text('Exact saturation perturbation controls: '+robustness+' Gauss/Radau moment cases, clock offsets tending to zero while individual weights diverge as the inverse square.');
