const text=console.log;
const assert=(x,m='assert')=>{if(!x)throw Error(m)};
const fac=[1n];function ff(n){while(fac.length<=n)fac.push(fac.at(-1)*BigInt(fac.length));return fac[n]}
const B=(n,k)=>k<0||k>n?0n:ff(n)/(ff(k)*ff(n-k));
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a}
const q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);assert(b!==0n);if(b<0n){a=-a;b=-b}let g=gcd(a,b);return[a/g,b/g]};
const Z=q(0),I=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]),neg=a=>[-a[0],a[1]],eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],sg=a=>a[0]<0n?-1:a[0]>0n?1:0;
const trim=P=>{P=P.slice();while(P.length&&!P.at(-1)[0])P.pop();return P};
const pa=(P,Q)=>trim(Array.from({length:Math.max(P.length,Q.length)},(_,i)=>add(P[i]||Z,Q[i]||Z)));
const ps=(P,z)=>trim(P.map(x=>mul(x,z)));
const pm=(P,Q)=>{let R=Array(Math.max(0,P.length+Q.length-1)).fill(Z);for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)R[i+j]=add(R[i+j],mul(P[i],Q[j]));return trim(R)};
const ev=(P,x)=>P.reduceRight((a,b)=>add(mul(a,x),b),Z);
const mon=n=>[...Array(n).fill(Z),I];
function rem(P,Q){P=trim(P);while(P.length>=Q.length&&P.length){let k=P.length-Q.length,c=div(P.at(-1),Q.at(-1));for(let j=0;j<Q.length;j++)P[j+k]=sub(P[j+k],mul(c,Q[j]));P=trim(P)}return P}
function integral(P,w=0,lambda=Z){let z=P.reduce((a,b,j)=>add(a,mul(b,q(1,j+w+1))),Z);return sub(z,mul(lambda,ev(P,I)))}
function jac(n,eps){let L=B(2*n+eps,n);return Array.from({length:n+1},(_,j)=>q((-1n)**BigInt(n-j)*B(n,j)*B(n+j+eps,n),L))}
function reflect(P){let n=P.length-1,R=Array(n+1).fill(Z);for(let j=0;j<=n;j++)for(let i=0;i<=j;i++)R[i]=add(R[i],mul(P[j],q((-1n)**BigInt(i+n)*B(j,i))));return R}
function sturm(P){let D=P.slice(1).map((a,j)=>mul(a,q(j+1))),L=[P];if(D.length)L.push(D);while(D.length){let R=rem(P,D).map(neg);if(!R.length)break;L.push(R);P=D;D=R}return L}
function variation(L,x){let s=L.map(P=>sg(ev(P,x))).filter(Boolean),n=0;for(let i=1;i<s.length;i++)n+=s[i]!==s[i-1];return n}
function interior(P){if(!P.length)return;let L=sturm(P);assert(sg(ev(P,Z))!==0&&sg(ev(P,I))!==0&&variation(L,Z)-variation(L,I)===P.length-1,'simple interior roots')}

function K(d){
 d=BigInt(d);
 const o=a=>[a,Z],zero=o(Z),one=o(I),root=[Z,I],A=(u,v)=>[add(u[0],v[0]),add(u[1],v[1])],N=u=>[neg(u[0]),neg(u[1])],S=(u,v)=>A(u,N(v));
 const M=(u,v)=>[add(mul(u[0],v[0]),mul(q(d),mul(u[1],v[1]))),add(mul(u[0],v[1]),mul(u[1],v[0]))];
 const Inv=u=>{let den=sub(mul(u[0],u[0]),mul(q(d),mul(u[1],u[1])));return[div(u[0],den),div(neg(u[1]),den)]},D=(u,v)=>M(u,Inv(v));
 const equal=(u,v)=>eq(u[0],v[0])&&eq(u[1],v[1]);
 const sign=u=>{let a=sg(u[0]),b=sg(u[1]);if(!a)return b;if(!b||a===b)return a;let z=sg(sub(mul(u[0],u[0]),mul(q(d),mul(u[1],u[1]))));return z>0?a:z<0?b:0};
 const power=(u,n)=>{let v=one;for(let i=0;i<n;i++)v=M(v,u);return v};
 return {o,zero,one,root,A,N,S,M,D,equal,sign,power}
}
function lagWeights(xs){
 return xs.map((x,i)=>{let P=[I];for(let j=0;j<xs.length;j++)if(i!==j)P=ps(pm(P,[neg(xs[j]),I]),div(I,sub(x,xs[j])));return integral(P)})
}
function output(p){
 let xs=[],b=[];
 if(p===2){xs=[q(1,2)];b=[I]}
 if(p===3){xs=[q(1,4),q(5,6)];b=[q(4,7),q(3,7)]}
 if(p===4){xs=[q(1,6),q(1,2),q(5,6)];b=[q(3,8),q(1,4),q(3,8)]}
 if(p===5){xs=[q(1,21),q(1,4),q(1,2),q(3,4),q(19,20)];b=lagWeights(xs)}
 if(p===6){xs=[q(1,20),q(1,4),q(1,2),q(3,4),q(19,20)];b=lagWeights(xs)}
 let mp=j=>xs.reduce((z,x,i)=>{let u=I;for(let k=0;k<j;k++)u=mul(u,x);return add(z,mul(b[i],u))},Z);
 assert(xs.every(x=>sg(x)>0&&sg(sub(I,x))>0)&&b.every(x=>sg(x)>0),'positive output rule');
 for(let j=0;j<p;j++)assert(eq(mp(j),q(1,j+1)),'output rule moments');
 assert(!eq(mp(p),q(1,p+1)),'next output moment');return{xs,b};
}
function fieldLag(xs,F){
 return xs.map((x,i)=>{
  let P=[F.one];
  for(let j=0;j<xs.length;j++)if(j!==i){let R=Array(P.length+1).fill(F.zero);for(let h=0;h<P.length;h++){R[h]=F.A(R[h],F.M(P[h],F.N(xs[j])));R[h+1]=F.A(R[h+1],P[h])}P=R.map(a=>F.D(a,F.S(x,xs[j])))}
  return P.reduce((a,b,i)=>F.A(a,F.M(b,F.o(q(1,i+1)))),F.zero)
 })
}
function local(k,kind,x,F,gamma){
 let xs=[],w=[],diag=F.zero,degree=0;
 if(kind==='ERK'){
  if(k===1){xs=[F.o(q(1,2))];w=[F.one]}
  else{xs=[F.M(F.o(q(1,6)),F.S(F.o(q(3)),F.root)),F.M(F.o(q(1,6)),F.A(F.o(q(3)),F.root))];w=[F.o(q(1,2)),F.o(q(1,2))]}
  degree=2*k-1;
 }else if(kind==='DIRK'){
  if(k===1){xs=[F.o(q(1,3))];w=[F.o(q(3,4))];diag=F.o(q(1,4))}
  else{xs=[F.M(F.o(q(1,10)),F.S(F.o(q(4)),F.root)),F.M(F.o(q(1,10)),F.A(F.o(q(4)),F.root))];let a=fieldLag([...xs,F.one],F);w=a.slice(0,2);diag=a[2]}
  degree=2*k;
 }else{
  assert(k===1);diag=F.D(gamma,x);let z=F.S(F.one,diag);
  xs=[F.D(F.S(F.o(q(1,2)),diag),z)];w=[z];degree=1;
 }
 assert(xs.every(y=>F.sign(y)>0&&F.sign(F.S(F.one,y))>0)&&w.every(y=>F.sign(y)>0)&&F.sign(diag)>=0,'positive local rule');
 for(let j=0;j<=degree;j++){
  let a=diag;for(let i=0;i<xs.length;i++)a=F.A(a,F.M(w[i],F.power(xs[i],j)));
  assert(F.equal(a,F.o(q(1,j+1))),'exact local quadrature')
 }
 return {xs,w,diag};
}
function trees(max){let T=[{ord:1,ch:[],gam:1n}];for(let n=2;n<=max;n++){let lim=T.length;function rec(r,j,c,g){if(!r){T.push({ord:n,ch:c.slice(),gam:BigInt(n)*g});return}for(let i=j;i<lim&&T[i].ord<=r;i++){c.push(i);rec(r-T[i].ord,i,c,g*T[i].gam);c.pop()}}rec(n-1,0,[],1n)}return T}
let results=[],eqct=0,failct=0;
for(let [kind,k,p] of [['ERK',1,1],['ERK',1,2],['ERK',1,3],['DIRK',1,1],['DIRK',1,2],['DIRK',1,3],['DIRK',1,4],['SDIRK',1,1],['SDIRK',1,2],['SDIRK',1,3],['ERK',2,5],['DIRK',2,6]]){
 let F=K(kind==='DIRK'&&k===2?6:3),A=[],b=[],gamma=F.o(q(1,1000));
 function stage(x,g){
  let row=[];
  if(g>0){
   let {xs,w,diag}=local(k,kind,x,F,gamma);
   for(let j=0;j<xs.length;j++)row.push([stage(F.M(x,xs[j]),g-1),F.M(x,w[j])]);
   if(kind!=='ERK')row.push([A.length,F.M(x,diag)]);
  }else if(kind==='SDIRK')row.push([A.length,gamma]);
  let i=A.length;A.push(row);b.push(F.zero);return i;
 }
 if(p===1){
  let d=kind==='ERK'?F.zero:kind==='SDIRK'?gamma:F.one;A.push(kind==='ERK'?[]:[[0,d]]);b.push(F.one);
 }else{let O=output(p);for(let i=0;i<O.xs.length;i++){let j=stage(F.o(O.xs[i]),p-1);b[j]=F.o(O.b[i])}}
 let s=A.length,c=A.map(r=>r.reduce((a,[j,z])=>F.A(a,z),F.zero));
 for(let i=0;i<s;i++){
  assert(A[i].filter(([j])=>j<i).length<=k&&A[i].every(([j,z])=>j<=i&&F.sign(z)>=0)&&F.sign(b[i])>=0&&F.sign(c[i])>=0,'physical nonnegative sparse rows');
  if(kind==='SDIRK')assert(A[i].some(([j,z])=>j===i&&F.equal(z,gamma)),'common gamma');
 }
 let T=trees(p+1),V=[],E=[],bad=0,one=Array(s).fill(F.one);
 for(let t of T){
  let v=one.slice();for(let j of t.ch)v=v.map((x,i)=>F.M(x,E[j][i]));V.push(v);
  E.push(A.map(row=>row.reduce((a,[j,z])=>F.A(a,F.M(z,v[j])),F.zero)));
  let weight=b.reduce((a,z,i)=>F.A(a,F.M(z,v[i])),F.zero),r=F.M(F.o(q(t.gam)),weight);
  if(t.ord<=p){assert(F.equal(r,F.one),'actual all-tree order');eqct++}else if(!F.equal(r,F.one))bad++;
  if(t.ord===p+1&&t.ch.length===p&&t.ch.every(j=>j===0))assert(!F.equal(r,F.one),'next bush fails');
 }
 assert(bad>0);failct+=bad;results.push([kind,k,p,s,b.filter(x=>F.sign(x)>0).length,bad]);
}
text('Positive actual sparse witnesses: '+results.length+' rational/quadratic-algebraic tableaux, '+eqct+' exact rooted-tree equations, '+failct+' next-grade failures, all physical coefficients/clocks checked nonnegative.');
text('Rows [class,k,order,stages,positive outputs,next failures]: '+JSON.stringify(results)+'.');

// Rational order-four common-diagonal path construction from a positive
// tensor grid, followed by an exact small-diagonal solve.
{
 let X=[q(1,8),q(3,8),q(5,8),q(7,8)],wx=[q(13,48),q(11,48),q(11,48),q(13,48)];
 let Y=[q(1,6),q(1,2),q(5,6)],wy=[q(3,8),q(1,4),q(3,8)],Zs=[q(1,4),q(3,4)],wz=[q(1,2),q(1,2)];
 let samples=[];
 for(let i=0;i<X.length;i++)for(let j=0;j<Y.length;j++)for(let l=0;l<Zs.length;l++){
  let x=X[i],y=mul(x,Y[j]),z=mul(y,Zs[l]);samples.push({x,y,z,b:mul(mul(wx[i],wy[j]),wz[l])})
 }
 let T=trees(5),n=T.filter(t=>t.ord<=4).length;assert(n===8);
 function pathProfile(s,gamma){
  let A=[[[0,gamma]],[[0,s.z],[1,gamma]],[[1,s.y],[2,gamma]],[[2,s.x],[3,gamma]]],V=[],E=[];
  for(let t of T){let v=Array(4).fill(I);for(let j of t.ch)v=v.map((a,i)=>mul(a,E[j][i]));V.push(v);E.push(A.map(row=>row.reduce((a,[j,z])=>add(a,mul(z,v[j])),Z)))}
  return V.map(v=>v[3])
 }
 let P=samples.map(s=>pathProfile(s,Z));
 for(let j=0;j<n;j++)assert(eq(samples.reduce((a,s,i)=>add(a,mul(s.b,P[i][j])),Z),q(1,T[j].gam)),'tensor explicit order4');
 let piv=[],chosen=[];
 for(let i=0;i<P.length;i++){
  let v=P[i].slice(0,n);for(let [r,w] of piv){let c=v[r];v=v.map((x,j)=>sub(x,mul(c,w[j])))}
  let r=v.findIndex(x=>x[0]!==0n);if(r<0)continue;let c=v[r];v=v.map(x=>div(x,c));piv.push([r,v]);chosen.push(i);if(chosen.length===n)break
 }
 assert(chosen.length===8,'full row rank');
 function linear(A,b){
  let V=A.map((r,i)=>[...r,b[i]]);
  for(let j=0;j<n;j++){
   let r=V.findIndex((v,i)=>i>=j&&v[j][0]);if(r<0)return null;
   [V[j],V[r]]=[V[r],V[j]];let v=V[j][j];V[j]=V[j].map(x=>div(x,v));
   for(let i=0;i<n;i++)if(i!==j){let a=V[i][j];V[i]=V[i].map((x,l)=>sub(x,mul(a,V[j][l])))}
  }return V.map(r=>r[n])
 }
 let found=null;
 for(let d=1;d<=12&&!found;d++){
  let gamma=q(1,10n**BigInt(d)),R=samples.map(s=>pathProfile(s,gamma));
  let rhs=Array.from({length:n},(_,j)=>sub(q(1,T[j].gam),samples.reduce((a,s,i)=>chosen.includes(i)?a:add(a,mul(s.b,R[i][j])),Z)));
  let w=linear(Array.from({length:n},(_,j)=>chosen.map(i=>R[i][j])),rhs);
  if(!w||w.some(a=>sg(a)<=0))continue;
  let b=samples.map(s=>s.b);for(let j=0;j<n;j++)b[chosen[j]]=w[j];
  let bad=0;for(let j=0;j<T.length;j++){
   let v=mul(q(T[j].gam),b.reduce((a,z,i)=>add(a,mul(z,R[i][j])),Z));
   if(T[j].ord<=4)assert(eq(v,I),'perturbed positive order4');else bad+=!eq(v,I)
  }
  assert(bad>0&&b.every(a=>sg(a)>0),'strict exact positive order4');
  found={gamma:String(gamma[0])+'/'+String(gamma[1]),selected:chosen,stages:96,positiveOutputs:b.length,failedOrder5:bad}
 }
 assert(!!found,'positive common-diagonal perturbation');
 text('Positive strict SDIRK bandwidth1 exact order4 rational witness: '+JSON.stringify(found)+'.');
}
