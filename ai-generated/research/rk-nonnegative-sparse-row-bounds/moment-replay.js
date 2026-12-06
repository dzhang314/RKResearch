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
let normct=0,errorct=0;
for(let k=1;k<=20;k++){
 let G=jac(k,0),R=reflect(jac(k,1)),g=integral(pm(G,G)),r=integral(pm([I,q(-1)],pm(R,R)));
 assert(eq(g,q(1,BigInt(2*k+1)*B(2*k,k)**2n))&&sg(g)>0,'Gauss norm');
 assert(eq(r,q(1,BigInt(2*k+2)*B(2*k+1,k)**2n))&&sg(r)>0,'Radau norm');normct+=2;
 let d=sub(integral(rem(mon(2*k),G)),q(1,2*k+1));
 let e=sub(integral(rem(mon(2*k+1),pm([q(-1),I],R))),q(1,2*k+2));
 assert(eq(d,neg(g))&&eq(e,r),'first omitted moment square identity');errorct+=2;
}
text('Positive local norm/error masks: '+normct+' exact positive rational norms and '+errorct+' first omitted moment identities for k1..20.');

let odd=0,modified=0,quad=0;
for(let m=1;m<=8;m++){
 let alpha=q(1,10n**BigInt(m+3)),P=pa(jac(m,0),ps(jac(m-1,0),alpha));interior(P);
 for(let j=0;j<m-1;j++){assert(eq(integral(pm(P,mon(j))),Z),'quasi-Gauss orthogonality');quad++}
 let Gprev=jac(m-1,0),hprev=integral(pm(Gprev,Gprev));assert(eq(integral(pm(P,mon(m-1))),mul(alpha,hprev)),'quasi-Gauss omitted error');
 for(let j=0;j<2*m-1;j++){assert(eq(integral(rem(mon(j),P)),q(1,j+1)),'odd exact moment remainder');quad++}
 assert(!eq(integral(rem(mon(2*m-1),P)),q(1,2*m)),'odd first omitted moment nonzero');odd++;
}
function solveModified(k,lambda){
 let h=(i,j)=>sub(q(1,i+j+1),lambda),A=Array.from({length:k},(_,i)=>[...Array.from({length:k},(_,j)=>h(i,j)),neg(h(i,k))]);
 for(let i=0;i<k;i++){
  let z=A[i][i];assert(sg(z)>0,'modified Gram positive leading pivot');
  A[i]=A[i].map(a=>div(a,z));for(let j=0;j<k;j++)if(j!==i){let c=A[j][i];A[j]=A[j].map((a,h)=>sub(a,mul(c,A[i][h])))}
 }return[...A.map(r=>r[k]),I]
}
for(let k=1;k<=8;k++){
 let lambda=q(1,10n**BigInt(k+3)),P=solveModified(k,lambda);interior(P);
 for(let j=0;j<k;j++){assert(eq(integral(pm(P,mon(j)),0,lambda),Z),'modified orthogonality');quad++}
 for(let j=0;j<2*k;j++){
  let y=integral(rem(mon(j),P),0,lambda);assert(eq(add(y,lambda),q(1,j+1)),'diagonal plus modified Gaussian moment');quad++;
 }
 modified++;
}
text('Constructive quadrature controls: '+odd+' exact odd-output quasi-Gauss root counts, '+modified+' small-diagonal modified Gram/root certificates, '+quad+' exact orthogonality and moment checks.');

let gammaMasks=0;
for(let p=5;p<=40;p++){
 let r=Math.floor((p-2)/2),P=Array.from({length:2*r+1},(_,j)=>q((-1n)**BigInt(j)*B(2*r,j)));
 assert(eq(integral(P),q(1,2*r+1)),'gamma mask constant');
 assert(eq(integral(pm(mon(1),P)),q(1,(2*r+1)*(2*r+2))),'gamma mask first moment');
 let value=sub(integral(pm(mon(1),P)),mul(q(3,p),integral(P)));assert(sg(value)<0,'forced top gamma excluded');gammaMasks++;
}
let mask=pm(mon(1),pm([q(-1,2),I],[q(-1),I]));
assert(eq(integral(mask),Z),'one-predecessor nodal mask zero moment');
let m=q(1,4),tr=q(1,2),target=q(1,3),frac=div(sub(target,m),sub(tr,m));
assert(eq(frac,q(1,3)));
let t4=mul(frac,q(1,5)),t3=mul(frac,q(1,4));
assert(eq(t4,q(1,15))&&eq(t3,q(1,12))&&eq(mul(t4,q(1,4)),q(1,60))&&eq(mul(t3,q(1,4)),q(1,48))&&!eq(q(1,48),q(1,24)),'one-predecessor saturation arithmetic');
text('Additional all-nonnegative bounds: '+gammaMasks+' exact common-diagonal mask moments excluding gamma=1/p; midpoint/trapezoid mixture saturation gives 1/60 and incompatible chain weight 1/48.');
