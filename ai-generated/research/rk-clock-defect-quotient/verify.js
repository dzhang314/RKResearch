const text=console.log;
const assert=(p,m='assertion failed')=>{if(!p)throw Error(m)};
const fact=[1n];function fac(n){while(fact.length<=n)fact.push(fact.at(-1)*BigInt(fact.length));return fact[n]}
const B=(n,k)=>k<0||k>n?0n:fac(n)/(fac(k)*fac(n-k));
function det(a){
 a=a.map(r=>r.slice());let n=a.length,sg=1n,prev=1n;
 if(!n)return 1n;
 for(let k=0;k<n-1;k++){
  let t=k;while(t<n&&a[t][k]===0n)t++;if(t===n)return 0n;
  if(t!==k){[a[t],a[k]]=[a[k],a[t]];sg=-sg}
  let p=a[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){let q=p*a[i][j]-a[i][k]*a[k][j];assert(q%prev===0n,'Bareiss division');a[i][j]=q/prev}a[i][k]=0n}prev=p;
 }
 return sg*a[n-1][n-1];
}
let bc=0,dc=0;
for(let r=0;r<=32;r++)for(let z=0;z<=r;z++){
 let n=r-z;
 assert(det(Array.from({length:n+1},(_,u)=>Array.from({length:n+1},(_,l)=>B(r+l,u))))===1n,'unit binomial matrix');bc++;
}
const pBig=(P,Q)=>{let H=Array(P.length+Q.length-1).fill(0n);P.forEach((x,i)=>Q.forEach((y,j)=>H[i+j]+=x*y));return H};
for(let eps of [0,1])for(let n=1;n<=24;n++)for(let mode=0;mode<4;mode++){
 let x=Array.from({length:n},(_,i)=>BigInt(mode===0?i+1:mode===1?-(i+2):mode===2?(i%2?-i-1:i+1):i+1));
 if(mode===3)x[n-1]=n>1?x[0]:0n;
 let P=eps?[0n,1n]:[1n];for(let y of x)P=pBig(P,[-y,1n]);
 let D=2*n+eps,L=fac(D),H=x.map(y=>Array.from({length:n},(_,k)=>P.reduce((a,b,j)=>a+b*(L/BigInt(j+k+1))*y**BigInt(j+k+1),0n)));
 let rhs=(-1n)**BigInt(n*(n+1)/2)*L**BigInt(n-1);
 for(let i=0;i<n;i++){rhs*=x[i]**BigInt(2+eps);for(let j=i+1;j<n;j++)rhs*=(x[j]-x[i])**3n}
 assert(det(H)===rhs,'clock determinant');dc++;
}
text('Integer interpolation: '+bc+' exact unimodular binomial systems, '+dc+' confluent clock determinants (including coincident/zero controls).');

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
function Module(s,O){
 const enc=v=>v.reduce((a,x)=>a*O.M+x,0),dec=x=>{let a=Array(s);for(let i=s-1;i>=0;i--){a[i]=x%O.M;x=Math.floor(x/O.M)}return a};
 let S=new Set([0]),E=[0],gens=[];
 const has=v=>S.has(enc(v));
 const add=v=>{if(has(v))return false;let k=1;while(k<O.M&&!has(O.scale(k,v)))k++;
  let prev=E.slice();
  for(let j=1;j<k;j++){let w=O.scale(j,v);for(let t of prev){let h=enc(O.vadd(dec(t),w));assert(!S.has(h),'coset unique');S.add(h);E.push(h)}}
  gens.push(v.slice());return true};
 return {has,add,gens,size:()=>E.length};
}
function basisUnits(s,O){
 let gen=[],piv=[],pending=[];
 const reduce=v=>{let w=v.slice();for(let i=0;i<gen.length;i++)w=O.vsub(w,O.scale(w[piv[i]],gen[i]));return w};
 const add=v=>{let w=reduce(v);if(w.every(x=>!x))return false;let j=w.findIndex(x=>O.unit(x));
  if(j<0){pending.push(w);return false}
  w=O.scale(O.inv(w[j]),w);piv.push(j);gen.push(w);
  let wait=pending;pending=[];for(let u of wait)add(u);return true};
 const size=()=>{assert(pending.every(v=>reduce(v).every(x=>!x)),'residual torsion in free basis');return gen.length};
 return {add,has:v=>reduce(v).every(x=>x===0),gens:gen,size};
}
function raw(A,O,D,ofGrade,small=true){
 let {e,v,one}=values(A,T,O,D),F=(small?Module:basisUnits)(A.length,O),E=small?null:basisUnits(A.length,O),i=0;
 for(let g=0;g<=D;g++){
  while(i<T.length&&T[i].ord===g+1){
   let t=T[i];let d=O.ofN(fac(t.ord)/t.gam);
   F.add(O.vsub(v[i],O.scale(d,e[g])));if(E)E.add(v[i]);i++;
  }ofGrade(g,F,e,E);
 }return F;
}
function close(A,O,S,mult=null){
 for(let i=0;i<S.gens.length;i++){
  let v=S.gens[i];S.add(O.mv(A,v));
  if(mult){for(let w of mult)S.add(O.had(v,w))}
  else for(let j=0;j<=i;j++)S.add(O.had(v,S.gens[j]));
 }return S;
}
function polyDet(A,O){
 let s=A.length,H=Array(s+1).fill(0);
 function rec(p,unused,sg,P){
  let i=p.length;
  if(i===s){H=H.map((a,j)=>O.mod(a+sg*(P[j]||0)));return}
  for(let k=0;k<unused.length;k++){let j=unused[k],Q=[O.mod(-A[i][j])];if(i===j)Q.push(1);
   rec([...p,j],unused.filter((_,r)=>r!==k),sg*(k%2?-1:1),O.pmul(P,Q))}
 }rec([],Array.from({length:s},(_,i)=>i),1,[1]);return H;
}
let ua=0,uc=0,ucShort=0,us=0,ui=0,uf=0,uz=0,un=0;
const mods=[2,3,4,5,6,7,8,9,10,11];
for(let M of mods)for(let s=1;s<=4;s++)for(let mode=0;mode<4;mode++)for(let rep=0;rep<3;rep++){
 let O=op(M),A=Array.from({length:s},()=>Array.from({length:s},()=>rng(M)));
 if(mode===1){for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)A[i][j]=0}
 if(mode===2){let u=Array.from({length:s},()=>rng(M)),w=Array.from({length:s},()=>rng(M));A=u.map(a=>w.map(b=>O.mul(a,b)))}
 if(mode===3){let a=rng(M);for(let i=0;i<s;i++)A[i][0]=O.mod(a-A[i].slice(1).reduce((x,y)=>x+y,0))}
 let one=Array(s).fill(1),c=O.mv(A,one),m=new Set(c).size,eps=c.includes(0)?1:0,Dc=2*m-eps,chi=polyDet(A,O);
 assert(chi[s]===1,'monic CH');let z=0;while(z<s&&!chi[z])z++;let Da=2*s-z;
 let short=mode===2&&s>=2?3:mode===3?2:Da,D=Math.max(Dc,Da,short),ch=Array(s).fill(0);
 let Fp=raw(A,O,D,(g,F,e)=>{
  if(g===Da){assert(F.has(e[g]),'CH defect');for(let j=0;j<=s;j++)ch=O.vadd(ch,O.scale(chi[j],e[j]));assert(ch.every(x=>!x),'Cayley Hamilton');ua++}
  if(g===Dc){assert(F.has(O.scale(O.ofN(fac(m)),e[g]))&&F.has(O.power(c,g)),'clock raw defects');uc++}
  if(g===short&&mode>=2){assert(F.has(e[g]),'short recurrence');ucShort++}
 });
 let E=Module(s,O);E.add(one);close(A,O,E);let J=Module(s,O);J.add(c);close(A,O,J,E.gens);
 let F=Module(s,O);let AE=E.gens.map(v=>O.mv(A,v));
 for(let i=0;i<E.gens.length;i++)for(let j=0;j<=i;j++)
  F.add(O.vsub(O.had(AE[i],AE[j]),O.mv(A,O.vadd(O.had(E.gens[i],AE[j]),O.had(AE[i],E.gens[j])))));
 close(A,O,F,E.gens);
 for(let v of F.gens)assert(J.has(v),'F<=J');for(let v of Fp.gens)assert(F.has(v),'raw finite <= RB ideal');us++;
 let P=J;
 for(let k=1;k<Da;k++){let Q=Module(s,O);for(let v of P.gens)for(let w of J.gens)Q.add(O.had(v,w));P=Q}
 for(let v of P.gens)assert(F.has(v),'I^Da nilpotence');ui++;
 if([2,3,5,7,11].includes(M)){
  assert(F.size()===J.size(),'field positive ideal equality');
  let origin=Array.from({length:s},(_,i)=>J.gens.every(v=>!v[i])).some(Boolean);
  assert(E.size()/F.size()===(origin?M:1),'field origin quotient');uf++;if(origin)uz++;
 }else if(F.size()!==J.size())un++;
}
text('Raw finite defects: '+ua+' characteristic-recurrence and '+uc+' clock-power inclusions; '+ucShort+' short recurrences. '+us+' finite operated-ideal closures and '+ui+' ideal-nilpotence replays. '+uf+' field quotients (origin present '+uz+'), '+un+' composite-ring examples with strict positive/shape ideal difference.');

let paid=0,qchecks=0;
for(let M of [29,31,221,323])for(let n=1;n<=5;n++)for(let eps of [0,1])for(let rep=0;rep<4;rep++){
 let O=op(M),xs=Array.from({length:n},(_,i)=>i+1),c=eps?[0,...xs]:xs.slice();c.push(c[rng(c.length)]);let s=c.length,m=n+eps,D=2*m-eps;
 let A=Array.from({length:s},(_,i)=>{let v=Array.from({length:s},()=>rng(M));v[0]=O.mod(c[i]-v.slice(1).reduce((a,b)=>a+b,0));return v});
 assert(JSON.stringify(O.mv(A,Array(s).fill(1)))===JSON.stringify(c),'clock definition');
 let P=[1];for(let x of new Set(c))P=O.pmul(P,[O.mod(-x),1]);
 let Q=[];
 for(let k=0;k<n;k++){let Qp=O.intp([...Array(k).fill(0),...P]),v=c.map(x=>O.peval(Qp,x)),h=Array(s).fill(0);
  for(let j=0;j<=m;j++){let d=j+k+1,q=O.vsub(O.scale(d,O.mv(A,O.power(c,d-1))),O.power(c,d));h=O.vsub(h,O.scale(O.mul(P[j],O.inv(d)),q))}
  assert(JSON.stringify(v)===JSON.stringify(h),'primitive Q identity');Q.push(v);qchecks++;
 }
 let Dm=det(xs.map((x,i)=>Q.map(v=>BigInt(v[i+eps]))));assert(O.unit(Number(Dm%BigInt(M))),'clock module basis');paid++;
}
text('Paid primitive interpolation: '+paid+' separated-clock tableaux in fields/composite rings, '+qchecks+' exact primitive-combination checks and unit determinants.');

function solve(A,b,O){
 let n=A.length,V=A.map((r,i)=>[...r,b[i]]);
 for(let i=0;i<n;i++){
  let k=V.findIndex((r,j)=>j>=i&&O.unit(r[i]));assert(k>=0,'invertible moment matrix');
  [V[i],V[k]]=[V[k],V[i]];let r=O.inv(V[i][i]);V[i]=O.scale(r,V[i]);
  for(let j=0;j<n;j++)if(j!==i)V[j]=O.vsub(V[j],O.scale(V[j][i],V[i]));
 }return V.map(r=>r[n]);
}
const isPrime=x=>{if(x<2)return false;for(let i=2;i*i<=x;i++)if(x%i===0)return false;return true};
function orth(n,eps,O){return [...solve(Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>O.inv(i+j+eps+1))),Array.from({length:n},(_,i)=>O.mod(-O.inv(i+n+eps+1))),O),1]}
function nodes(m,eps){
 let n=m-eps;
 for(let p=2*m+3;p<=5000;p++)if(isPrime(p)){
  let O=op(p),P=orth(n,eps,O),xs=[];
  for(let j=1;j<p;j++)if(O.peval(P,j)===0)xs.push(j);
  if(xs.length===n){return {p,xs}}
 }throw Error('splitting prime not found '+m+' '+eps)
}
function collocation(xs,O){
 let L=xs.map((x,i)=>{let P=[1],d=1;for(let j=0;j<xs.length;j++)if(j!==i){P=O.pmul(P,[O.mod(-xs[j]),1]);d=O.mul(d,O.mod(x-xs[j]))}return O.intp(O.scale(O.inv(d),P))});
 return {A:xs.map(x=>L.map(P=>O.peval(P,x))),b:L.map(P=>O.peval(P,1))};
}
let sat=0,satRows=[],treeChecks=0,quotChecks=0;
for(let m=1;m<=5;m++)for(let eps of [0,1]){
 let {p,xs}=nodes(m,eps),n=m-eps,D=2*m-eps;
 for(let exponent of [1,2]){
  let O=op(p**exponent),P=orth(n,eps,O),cl=xs.slice();
  if(exponent===2)cl=xs.map(x=>{
   let f=O.peval(P,x);assert(f%p===0,'Hensel initial');
   let Fi=P.slice(1).map((a,j)=>O.mul(a,j+1)),Fp=op(p),k=Fp.mul(Fp.mod(-f/p),Fp.inv(Fp.mod(O.peval(Fi,x))));
   let y=x+p*k;assert(O.peval(P,y)===0,'Hensel root');return y});
  if(eps)cl.unshift(0);
  let {A,b}=collocation(cl,O);assert(JSON.stringify(O.mv(A,Array(m).fill(1)))===JSON.stringify(cl),'collocation clocks');
  let {e,v}=values(A,T,O,D),failed=0;
  for(let i=0;i<v.length;i++){let t=T[i],X=O.mul(O.ofN(t.gam),O.dot(b,v[i]));if(t.ord<=D){assert(X===1,'collocation exact order');treeChecks++}else failed+=X!==1}
  assert(failed>0,'exact next-order failure');
  let rank=[];
  raw(A,O,D,(a,F,e,E)=>{let d=E.size()-F.size();assert(d===Math.min(a+1,2*m-a),'quotient profile');rank.push(d);quotChecks++},false);
  assert(O.unit(O.dot(b,O.power(cl,D-1))),'nonzero top clock moment');
  satRows.push([m,eps,p,exponent,D,rank]);sat++;
 }
}
text('Clock-saturated exact replays: '+sat+' Gauss/left-Radau tableaux over finite fields and prime-square rings, '+treeChecks+' exact order equations and '+quotChecks+' free quotient grades; every next order fails.');
text('Rows [clock count,zero,prime,exponent,order,quotient ranks]: '+JSON.stringify(satRows)+'.');
// Guard examples, with a paid factorial but nonunit clock and with zero clock but no origin.
{
 let O=op(25),A=[[5]],c=[5];raw(A,O,2,(g,F)=>{if(g===2)assert(!F.has(c)&&F.size()===1,'nonunit clock guard')});
 O=op(17);let A2=[[1,16],[0,O.mul(2,O.inv(3))]],b=[O.inv(4),O.mul(3,O.inv(4))],c2=O.mv(A2,[1,1]),{v}=values(A2,T,O,2);
 for(let i=0;i<v.length;i++)assert(O.mul(O.ofN(T[i].gam),O.dot(b,v[i]))===1,'zero clock order3');
 assert(O.mv(A2,c2)[0]!==0,'not origin');raw(A2,O,2,(g,F,e,E)=>{if(g===2)assert(E.size()-F.size()===1,'no-origin quotient differs')},false);
}
text('Both sharp hypothesis guards pass: paid nonunit clock (prime-square ring) and zero clock without origin (order three).');

// Independent graded generation after the exhaustive small-grade checks:
// positive trees come from A E_{g-1}, prior trees and products;
// raw defects come from A F_{g-1}, prior defects, tree*defect products,
// and the chain-pair product differences (derived by expanding a rooted sum).
function graded(A,O,N,make){
 let s=A.length,one=Array(s).fill(1),e=[one],J=[make(s,O)],F=[make(s,O)],E=[make(s,O)];E[0].add(one);
 for(let g=1;g<=N;g++){
  let U=make(s,O),V=make(s,O),W=make(s,O);e.push(O.mv(A,e.at(-1)));
  for(let v of J[g-1].gens)U.add(v);
  for(let v of E[g-1].gens)U.add(O.mv(A,v));
  for(let v of F[g-1].gens){V.add(v);V.add(O.mv(A,v))}
  for(let i=1;i<g;i++){
   for(let v of J[i].gens){
    for(let w of J[g-i].gens)U.add(O.had(v,w));
    for(let w of F[g-i].gens)V.add(O.had(v,w));
   }
   V.add(O.vsub(O.had(e[i],e[g-i]),O.scale(O.ofN(B(g,i)),e[g])));
  }
  W.add(one);for(let v of U.gens)W.add(v);
  // Exact submodule creation above may encounter nonunit generators only in
  // Module (not field basis); all accepted generators are retained.
  J.push(U);F.push(V);E.push(W);
 }
 return {J,F,E};
}
let gf=0,gg=0,ge=0,gmax=0;
for(let p of [2,3,5,7,11,17])for(let s=1;s<=5;s++)for(let kind=0;kind<3;kind++)for(let rep=0;rep<2;rep++){
 let O=op(p),A=Array.from({length:s},()=>Array.from({length:s},()=>rng(p)));
 if(kind)for(let i=0;i<s;i++)for(let j=i+(kind===1?1:0);j<s;j++)A[i][j]=0;
 let chi=polyDet(A,O),z=0;while(z<s&&!chi[z])z++;let D=2*s-z,H=(s+1)*(D-1),N=Math.max(2*s,H+2),{J,F,E}=graded(A,O,N,basisUnits);
 raw(A,O,2*s,(a,X,e,Y)=>{
  assert(X.size()===F[a].size()&&Y.size()===E[a].size(),'graded exhaustive rank');
  for(let v of X.gens)assert(F[a].has(v),'graded exhaustive defect equality');
  for(let v of Y.gens)assert(E[a].has(v),'graded exhaustive tree equality');gg++;
 },false);
 for(let a=H;a<=N;a++){
  assert(F[a].size()===J[a].size(),'arbitrary-field finite completion');
  for(let v of J[a].gens)assert(F[a].has(v),'positive-tree span equals defect');ge++;
 }gf++;gmax=Math.max(gmax,H);
}
text('Arbitrary-field graded completion: '+gf+' tableaux across six characteristics, '+gg+' exhaustive grade cross-checks, '+ge+' completion grades passed (largest certified H='+gmax+').');
let low=0,post=0;
for(let p of [3,5,7,11])for(let exp of [1,2]){
 if(exp===2&&p>5)continue;
 let O=op(p**exp);
 for(let m=1;m<=Math.min(3,Math.floor(p/2));m++)for(let eps of [0,1])for(let rep=0;rep<2;rep++){
  let c=Array.from({length:m},(_,i)=>i+1-eps),D=2*m-eps;
  if(m<=2)c.push(c[rng(c.length)]);let s=c.length;
  let A=Array.from({length:s},(_,i)=>{let r=Array.from({length:s},()=>rng(O.M));r[0]=O.mod(c[i]-r.slice(1).reduce((a,b)=>a+b,0));return r});
  let N=p+2,{J,F}=graded(A,O,N,exp===1?basisUnits:Module);
  for(let a=D;a<=N;a++){
   assert(F[a].size()===J[a].size(),'only low units needed');
   for(let v of J[a].gens)assert(F[a].has(v),'low-unit completion equality');
   if(a>=p)post++;
  }low++;
 }
}
text('Low-unit extension: '+low+' separated-clock tableaux over prime/prime-square rings; '+post+' grades at or beyond the characteristic-prime factorial failure pass exactly.');
