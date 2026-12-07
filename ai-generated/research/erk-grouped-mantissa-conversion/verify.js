// Exact arithmetic, dependency-free ES2020.
function check(x,msg){if(!x)throw Error(msg||"assertion failed");}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
function q(a,b=1n){if(Array.isArray(a))return a;a=BigInt(a);b=BigInt(b);check(b!==0n,"division");if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return[a/g,b/g];}
const qa=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),qn=a=>q(-a[0],a[1]),qs=(a,b)=>qa(a,qn(b)),qm=(a,b)=>q(a[0]*b[0],a[1]*b[1]),qd=(a,b)=>q(a[0]*b[1],a[1]*b[0]),qe=(a,b)=>a[0]===b[0]&&a[1]===b[1],qc=(a,b)=>{const t=a[0]*b[1]-b[0]*a[1];return t<0n?-1:t>0n?1:0;},qab=a=>a[0]<0n?qn(a):a;
const Q={z:q(0),o:q(1),from:q,a:qa,n:qn,m:qm,inv:x=>qd(q(1),x),eq:qe};
function prime(p){const from=x=>((Number(x)%p)+p)%p;return{z:0,o:1,from,a:(a,b)=>from(a+b),n:a=>from(-a),m:(a,b)=>from(a*b),inv:a=>{for(let b=1;b<p;b++)if(from(a*b)===1)return b;throw Error("noninvertible");},eq:(a,b)=>a===b};}
function sum(F,arr){return arr.reduce((a,b)=>F.a(a,b),F.z);}
function dot(F,a,b){return sum(F,a.map((x,i)=>F.m(x,b[i])));}
function mv(F,A,v){return A.map(r=>dot(F,r,v));}
function had(F,a,b){return a.map((x,i)=>F.m(x,b[i]));}
function zeros(F,n,m=n){return Array.from({length:n},()=>Array(m).fill(F.z));}
class Basis{
 constructor(F,n){this.F=F;this.n=n;this.b=[];this.p=[];}
 red(vec){let v=vec.slice(),F=this.F;for(let k=0;k<this.b.length;k++){const x=v[this.p[k]];if(!F.eq(x,F.z))v=v.map((z,i)=>F.a(z,F.n(F.m(x,this.b[k][i]))));}return v;}
 add(vec){let v=this.red(vec),F=this.F;const p=v.findIndex(x=>!F.eq(x,F.z));if(p<0)return false;const inv=F.inv(v[p]);v=v.map(x=>F.m(x,inv));this.b.push(v);this.p.push(p);return true;}
 contains(v){return this.red(v).every(x=>this.F.eq(x,this.F.z));}
}
let seed=20261207;
function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;}


const p2=e=>e>=0?q(1n<<BigInt(e)):q(1,1n<<BigInt(-e)),sgn=x=>x[0]<0n?-1:1,pow=(x,k)=>{let a=q(1);while(k--)a=qm(a,x);return a;},sumq=a=>a.reduce(qa,q(0)),dyadic=x=>(x[1]&(x[1]-1n))===0n;
function exponent(x){x=qab(x);check(x[0]!==0n,"zero exponent");let e=x[0].toString(2).length-x[1].toString(2).length;while(qc(x,p2(e))<0)e--;while(qc(x,p2(e+1))>=0)e++;return e;}
function mant(x){return qd(qab(x),p2(exponent(x)));}
function round(x,k,truncate=false){if(!x[0])return x;const S=BigInt(sgn(x)),step=p2(exponent(x)-k+1),v=qd(qab(x),step);let n=v[0]/v[1],r=v[0]%v[1];if(!truncate&&(2n*r>v[1]||(2n*r===v[1]&&(n%2n))))n++;return qm(q(S*n),step);}
function error(m,k){return qs(round(m,k),m);}
function tie(m,k){return qd(m,p2(1-k))[1]===2n;}
function flat(A,b){return b.concat(A.flat());}
function groups(xs){let reps=[];for(const x of xs){if(!x[0]||dyadic(x))continue;const m=mant(x);if(!reps.some(r=>dyadic(qs(m,r))||dyadic(qa(m,r))))reps.push(m);}return reps;}
function direction(x,reps){const d=Array(reps.length).fill(q(0));if(!x[0]||dyadic(x))return d;const m=mant(x),i=reps.findIndex(r=>dyadic(qs(m,r))||dyadic(qa(m,r)));check(i>=0,"missing class");const eta=dyadic(qs(m,reps[i]))?1:-1;d[i]=qm(q(sgn(x)*eta),p2(exponent(x)));return d;}
function perturb(x,reps,d){return qa(x,dot(Q,direction(x,reps),d));}
function matrix(rows){const s=rows.length;return rows.map(r=>Array.from({length:s},(_,j)=>r[j]??q(0)));}
function table(A,b){return{A:matrix(A.map(r=>r.map(x=>Array.isArray(x)?q(...x):q(x)))),b:b.map(x=>Array.isArray(x)?q(...x):q(x))};}
function maps(T,f){return{A:T.A.map(r=>r.map(f)),b:T.b.map(f)};}
function eqT(T,U){return flat(T.A,T.b).every((x,i)=>qe(x,flat(U.A,U.b)[i]));}
function trees(K){let t=[{n:1,cs:[],fac:1n}];for(let n=2;n<=K;n++){const stop=t.length,cs=[];function go(rem,i){if(!rem){let fac=BigInt(n);for(const c of cs)fac*=t[c].fac;t.push({n,cs:cs.slice(),fac});return;}for(let k=i;k<stop&&t[k].n<=rem;k++){cs.push(k);go(rem-t[k].n,k);cs.pop();}}go(n-1,0);}return t;}
const ts=trees(5);
function weights(T){let s=T.b.length,phi=[],w=[],rows=T.A.map(r=>r.map((x,j)=>[x,j]).filter(([x])=>x[0]));for(const t of ts){let p=Array(s).fill(q(1));for(const j of t.cs)p=p.map((v,i)=>qm(v,sumq(rows[i].map(([x,k])=>qm(x,phi[j][k])))));phi.push(p);w.push(qm(q(t.fac),dot(Q,T.b,p)));}return w;}
function sameWeights(T,U){let w=weights(T),z=weights(U);w.forEach((x,i)=>{check(qe(x,z[i]),"tree weight equality");receipt.treeChecks++;});}
function expand(T,parts){const s=T.b.length,A=T.A.map(r=>r.map(parts)),b=T.b.map(parts),M=Math.max(1,...A.flat().map(r=>r.length),...b.map(r=>r.length)),N=zeros(Q,s*M),v=Array(s*M).fill(q(0));for(let i=0;i<s;i++)for(let k=0;k<M;k++){v[i*M+k]=b[i][k]??q(0);for(let j=0;j<i;j++)for(let l=0;l<M;l++)N[i*M+k][j*M+l]=A[i][j][l]??q(0);}return{A:N,b:v,M};}
function aggregate(U,s){let M=U.M,N=zeros(Q,s),b=Array(s).fill(q(0));for(let i=0;i<s;i++){b[i]=sumq(U.b.slice(i*M,(i+1)*M));for(let j=0;j<s;j++){N[i][j]=sumq(U.A[i*M].slice(j*M,(j+1)*M));for(let k=1;k<M;k++)check(qe(N[i][j],sumq(U.A[i*M+k].slice(j*M,(j+1)*M))),"clone row aggregate");}}return{A:N,b};}
function aggMap(U,s,f){return aggregate({...maps(U,f),M:U.M},s);}
function block(T,M){const s=T.b.length,A=zeros(Q,s*M),b=Array(s*M).fill(q(0));for(let k=0;k<M;k++)for(let i=0;i<s;i++){b[k*s+i]=qd(T.b[i],q(M));for(let j=0;j<s;j++)A[k*s+i][k*s+j]=T.A[i][j];}return{A,b};}
// Univariate polynomial direction, independent exact elementary-weight recursion.
function pa(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>qa(a[i]??q(0),b[i]??q(0)));}
function pm(a,b){let c=Array(a.length+b.length-1).fill(q(0));for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=qa(c[i+j],qm(a[i],b[j]));return c;}
function ps(a,s){return a.map(x=>qm(x,s));}
function pSum(a){return a.reduce(pa,[q(0)]);}
function pWeights(T,delta){const s=T.b.length,A=T.A.map((r,i)=>r.map((x,j)=>[x,delta.A[i][j]])),b=T.b.map((x,i)=>[x,delta.b[i]]),rows=A.map(r=>r.map((x,j)=>[x,j]).filter(([x])=>x.some(v=>v[0]))),phi=[],w=[];
 for(const t of ts){let p=Array(s).fill([q(1)]);for(const j of t.cs)p=p.map((v,i)=>pm(v,pSum(rows[i].map(([x,k])=>pm(x,phi[j][k])))));phi.push(p);w.push(ps(pSum(p.map((v,i)=>pm(v,b[i]))),q(t.fac)));}return w;}
function checkPoly(T,U,reps,rho){const d=reps.map((_,i)=>q((i%5)-2,7)),delta=x=>qs(perturb(x,reps,d),x),p=pWeights(T,maps(T,delta)),z=pWeights(U,maps(U,delta));for(let i=0;i<p.length;i++)for(let k=0;k<Math.max(p[i].length,z[i].length);k++){check(qe(z[i][k]??q(0),qm(p[i][k]??q(0),pow(rho,k))),"grouped polynomial coefficient");receipt.polyCoefficients++;}}
function independentGrad(T){const s=T.b.length,coords=[];T.b.forEach((x,i)=>{if(x[0])coords.push([i,-1,x]);});T.A.forEach((r,i)=>r.forEach((x,j)=>{if(x[0])coords.push([i,j,x]);}));let W=ts.map(()=>[]);for(const [i,j,x] of coords){let D={A:zeros(Q,s),b:Array(s).fill(q(0))};if(j<0)D.b[i]=x;else D.A[i][j]=x;const p=pWeights(T,D);for(let k=0;k<p.length;k++)W[k].push(p[k][1]??q(0));}return W;}
function exactBits(d){if(!d[0])return[];check(dyadic(d),"non-dyadic leading part");let n=qab(d)[0],step=qd(q(sgn(d)),q(d[1])),out=[];while(n){if(n&1n)out.push(step);n>>=1n;step=qm(step,q(2));}return out;}
function chunks(x,k,M){let r=x,out=[];for(let i=1;i<M;i++){let v=round(r,k,true);out.push(v);r=qs(r,v);}out.push(r);return out;}
function period(xs){let L=1n;for(const x of xs){let d=x[1];while(d%2n===0n)d/=2n;if(d===1n)continue;let a=2n%d,k=1n;while(a!==1n){a=a*2n%d;k++;}L=L/gcd(L,k)*k;}return Number(L);}
function fixedParts(x,K){if(!x[0])return[];let rho=p2(-K),d=qm(qs(q(1),rho),x);check(dyadic(d),"rational leading dyadic");return exactBits(d).concat([qm(rho,x)]);}
const receipt={mantissaPairs:0,ties:0,eventualPairs:0,examplePhases:0,groupedReplays:0,replicaWeights:0,independentNorms:0,treeChecks:0,polyCoefficients:0,chunkChecks:0,uniformChecks:0,rationalContractions:0,quotientChecks:0,examples:[]};
// Exhaustive small rational mantissas at fixed precision, including midpoint parity.
let m=[];for(let d=1;d<=14;d++)for(let n=d;n<2*d;n++){let x=q(n,d);if(!m.some(y=>qe(x,y)))m.push(x);}
for(let k=2;k<=8;k++){const step=p2(1-k),err=m.map(x=>error(x,k));for(let i=0;i<m.length;i++)for(let j=i;j<m.length;j++){if(!err[i][0]||!err[j][0])continue;
 const relations=[1,-1].map(eta=>[eta,qd(qs(m[i],qm(q(eta),m[j])),step)]).filter(([_,v])=>v[1]===1n);
 check(qe(qab(err[i]),qab(err[j]))===(relations.length>0),"finite lattice equivalence");receipt.mantissaPairs++;
 for(const [eta,v] of relations){let flip=tie(m[j],k)&&((v[0]<0n?-v[0]:v[0])%2n)!==0n;check(qe(err[i],qm(q(flip?-eta:eta),err[j])),"tie translation sign");if(tie(m[j],k))receipt.ties++;}
}}
const nd=m.filter(x=>!dyadic(x));for(let i=0;i<nd.length;i++)for(let j=i;j<nd.length;j++){const plus=dyadic(qs(nd[i],nd[j])),minus=dyadic(qa(nd[i],nd[j]));check(!(plus&&minus),"unique nondyadic sign");for(const k of [16,19,24]){const a=error(nd[i],k),b=error(nd[j],k);check(qe(qab(a),qab(b))===(plus||minus),"eventual equivalence");if(plus||minus)check(qe(a,plus?b:qn(b)),"eventual sign");receipt.eventualPairs++;}}
for(let k=2;k<=96;k++){
 const one=[q(1,3),q(5,12),q(1,4)],two=[q(1,3),q(2,3)],three=[q(2,7),q(9,28),q(11,28)];
 check(qe(sumq(one.map(x=>round(x,k))),q(1)),"reflected consistency");
 check(qe(qab(qs(sumq(two.map(x=>round(x,k))),q(1))),p2(-k-1)),"coherent residual");
 check(qe(sumq(three.map(x=>round(x,k))),q(1)),"distinct class cancellation");
 for(const [xs,G,C] of [[one,q(0),1],[two,q(3,4),1],[three,q(3,4),3]]){const reps=groups(xs),g=reps.map((_,j)=>sumq(xs.map(x=>direction(x,reps)[j])));check(reps.length===C&&qe(sumq(g.map(qab)),G),"grouped consistency norm");}receipt.examplePhases+=3;
}
const methods=[
 table([[],[[2,3]]],[[1,4],[3,4]]),
 table([[],[1]],[[1,2],[1,2]]),
 table([[],[1],[[1,4],[1,4]]],[[1,6],[1,6],[2,3]]),
 table([[],[[1,2]],[0,[1,2]],[0,0,1]],[[1,6],[1,3],[1,3],[1,6]]),
 table([[],[[1,3]],[[-1,3],1],[1,-1,1]],[[1,8],[3,8],[3,8],[1,8]]),
 table([[],[[5,7]],[[-2,5],[3,7]]],[[2,7],[9,28],[11,28]])
];
// Actual class replay for rational tables.
for(const T of methods){const reps=groups(flat(T.A,T.b));for(let k=16;k<=40;k++){const d=reps.map(m=>error(m,k)),U=maps(T,x=>perturb(x,reps,d));check(eqT(U,maps(T,x=>round(x,k))),"actual grouped reconstruction");receipt.groupedReplays++;}}
// Exact block invariance and independent norm reduction. Use 2,4 copies.
for(const T of methods.slice(0,4))for(const M of [2,4]){
 const U=block(T,M),reps=groups(flat(T.A,T.b).concat(flat(U.A,U.b)));sameWeights(T,U);checkPoly(T,U,reps,q(1));
 for(const k of [2,5,12,24])sameWeights(maps(T,x=>round(x,k)),maps(U,x=>round(x,k)));
 const J=independentGrad(T),K=independentGrad(U);for(let i=0;i<J.length;i++){check(qe(sumq(J[i].map(qab)),sumq(K[i].map(qab))),"replica L1");check(qe(sumq(J[i].map(x=>pow(x,2))),qm(q(M),sumq(K[i].map(x=>pow(x,2))))),"replica L2");receipt.independentNorms+=2;}
 receipt.replicaWeights++;
}
// More general equitable splitting, including signed powers of two.
for(const T of methods.slice(0,5))for(const split of [[q(1,2),q(1,4),q(1,4)],[q(1),q(1),q(-1)]]){
 const U=expand(T,x=>split.map(a=>qm(a,x))),s=T.b.length;check(eqT(aggregate(U,s),T),"nominal aggregate");sameWeights(T,U);
 const reps=groups(flat(T.A,T.b).concat(flat(U.A,U.b)));checkPoly(T,U,reps,q(1));
 for(let k=2;k<=12;k++){check(eqT(aggMap(U,s,x=>round(x,k)),maps(T,x=>round(x,k))),"replication RNE");receipt.quotientChecks++;}
}
// Exact q-bit chunk and fixed all-precision half-ulp contraction.
let xs=[];for(let k=0;k<35;k++)xs.push(qm(q(rnd(31)-15||1,1+rnd(29)),p2(rnd(13)-6)));
for(const x of xs){const e=exponent(x);
 for(let k=2;k<=8;k++)for(let M=1;M<=5;M++){const a=chunks(x,k,M);check(qe(sumq(a),x)&&a.every((v,i)=>!v[0]||sgn(v)===sgn(x)),"signed chunk sum");for(let i=0;i<M-1;i++)check(qe(round(a[i],k),a[i]),"exact chunk");const E=qab(qs(sumq(a.map(v=>round(v,k))),x));check(qc(E,p2(e-M*k))<=0,"effective precision bound");receipt.chunkChecks++;}
 for(const K of [1,3,7,12]){const d=round(x,K,true),a=exactBits(d).concat([qs(x,d)]);check(qe(sumq(a),x)&&a.length<=K+1,"fixed leading pieces");for(let k=2;k<=18;k++){const E=qab(qs(sumq(a.map(v=>round(v,k))),x));check(qc(E,p2(e-K-k))<=0,"uniform residual amplitude");receipt.uniformChecks++;}}
}
// Rational exact all-precision contraction and directional homogeneous coefficients.
for(const T of methods){const L=period(flat(T.A,T.b)),s=T.b.length;for(const m of [1,2,3]){const K=L*m,rho=p2(-K),U=expand(T,x=>fixedParts(x,K));check(eqT(aggregate(U,s),T),"nominal contracted quotient");
 const reps=groups(flat(T.A,T.b).concat(flat(U.A,U.b)));for(let k=2;k<=28;k++){const Q0=aggMap(U,s,x=>round(x,k)),want=maps(T,x=>qa(x,qm(rho,qs(round(x,k),x))));check(eqT(Q0,want),"exact coefficient contraction");receipt.rationalContractions+=flat(T.A,T.b).length;}
 // Direct tree and full directional-polynomial replay on the smaller refinements.
 if(m===1&&U.M<=12){sameWeights(T,U);checkPoly(T,U,reps,rho);for(const k of [2,7,24]){const Uq=maps(U,x=>round(x,k)),want=maps(T,x=>qa(x,qm(rho,qs(round(x,k),x))));sameWeights(Uq,want);}}
 receipt.examples.push({period:L,multiple:m,exponent:K,sourceStages:s,expandedStages:U.b.length});
}}
// Explicit two-origin Ralston split is sharper than direct storage at every precision.
const R=methods[0];for(const K of [2,4,8,12]){const rho=p2(-K),U=expand(R,x=>fixedParts(x,K));for(let k=2;k<=40;k++){const e=qs(weights(maps(R,x=>round(x,k)))[1],q(1)),f=qs(weights(maps(U,x=>round(x,k)))[1],q(1));check(qe(f,qm(rho,e)),"Ralston second moment");receipt.quotientChecks++;}}
console.log(JSON.stringify(receipt,null,2));
