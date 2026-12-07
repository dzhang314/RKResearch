"use strict";
const fs=require("fs"),path=require("path"),crypto=require("crypto");
const base=fs.readFileSync(path.join(__dirname,"../same-support-order3-radix/verify.js"),"utf8");
if(crypto.createHash("sha256").update(base).digest("hex")!=="525de51e80133631175c2d97a5c6199d89886d59f0fe043abf66112f3b6474e8")throw Error("pinned exact helper changed");
const cut=base.indexOf("function witness(p)");if(cut<0)throw Error("helper prefix not found");
const prefix=base.slice(0,cut);
const body=String.raw`

function egcd(a,b){const sa=a<0n?-1n:1n,sb=b<0n?-1n:1n;let u=1n,v=0n,x=0n,y=1n;a=abs(a);b=abs(b);while(b){const k=a/b;[a,b]=[b,a-k*b];[u,x]=[x,u-k*x];[v,y]=[y,v-k*y]}return [a,u*sa,v*sb]}
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){if(m===1n)return 0n;const [g,u]=egcd(a,m);assert(g===1n);return mod(u,m)}
function modq(x,m){return m===1n?0n:mod(x.n*inv(x.d,m),m)}
function removeB(n,B){n=abs(n);assert(n>0n);while(true){const g=gcd(n,B);if(g===1n)return n;n/=g}}
const ring=(x,B)=>removeB(x.d,B)===1n;
const unit=(x,B)=>x.n!==0n&&removeB(x.n,B)===1n&&ring(x,B);
function imod(x,B){assert(x.n!==0n&&ring(x,B));return removeB(x.n,B)}
function crt(r,m,s,n){assert(gcd(m,n)===1n);return mod(r+m*mod((s-r)*inv(m,n),n),m*n)}
function floorQ(x){let n=x.n/x.d;if(x.n<0n&&x.n%x.d!==0n)n--;return n}
function coset(t,m,r,tol,B,avoid=false){
  assert(m>0n&&gcd(m,B)===1n&&Z.lt(tol));
  let D=1n;while(new Q(m+1n,D).lt(tol)===false)D*=B;
  let k=floorQ(t.mul(new Q(D)));k+=mod(r*D-k,m);
  let z=new Q(k,D);
  if(avoid&&z.eq(t))z=new Q(k+m,D);
  assert(z.sub(t).abs().lt(tol)&&modq(z,m)===mod(r,m)&&ring(z,B));
  return z;
}
const near=(t,tol,B)=>ring(t,B)?t:coset(t,1n,0n,tol,B);
const sum=xs=>xs.reduce((a,b)=>a.add(b),Z);
const dot=(a,b)=>sum(a.map((x,i)=>x.mul(b[i])));
const clocks=A=>A.map(sum);
function check(A,b){
 const c=clocks(A), Ac=A.map(row=>dot(row,c));
 assert(A.every((row,i)=>row.slice(i).every(x=>x.eq(Z))));
 assert(sum(b).eq(O)&&dot(b,c).eq(q(1,2))&&dot(b,c.map(x=>x.pow(2))).eq(q(1,3))&&dot(b,Ac).eq(q(1,6)));
}
function from3(t){return {A:[[Z,Z,Z],[t.a,Z,Z],[t.d,t.e,Z]],b:[t.b1,t.b2,t.b3]}}
function serial(a){const c=q(3).mul(a).mul(O.sub(a));return from3(tab3(a,c,c))}
const middle=a=>from3(tab3(a,q(2,9).div(a),q(2,3)));
function firstZero(t){const a=O.add(t).div(q(2)),c=q(1,2).sub(O.div(q(6).mul(t))),b3=q(3).mul(t.pow(2)).div(O.add(q(3).mul(t.pow(2)))),e=O.div(q(6).mul(a).mul(b3));return from3(tab3(a,e,c))}
function sqrtFloor(x,D){const k=sqrti(x.n*D*D/x.d);const a=new Q(k,D);assert(a.pow(2).le(x)&&x.lt(new Q(k+1n,D).pow(2)));return a}
function repair(nom,i,j,x,B,eps) {
 const {A:A0,b:b0}=nom,N=A0.length,c0=clocks(A0);check(A0,b0);
 assert(i>0&&i<j&&A0[j][i].n!==0n&&b0[j].n!==0n&&c0[i].n!==0n&&unit(x,B));
 const A=A0.map(row=>row.map(a=>near(a,eps,B))),b=b0.map((v,k)=>k===0||k===i||k===j?Z:near(v,eps,B));
 const other=Array.from({length:N},(_,k)=>k).filter(k=>k!==i&&k!==j),c=clocks(A);
 let S1=q(1,2).sub(sum(other.map(k=>b[k].mul(c[k])))),S2=q(1,3).sub(sum(other.map(k=>b[k].mul(c[k].pow(2)))));
 let tweak=false;if(S1.eq(Z)&&S2.eq(Z)){const k=other.find(k=>b[k].n!==0n&&c[k].n!==0n);assert(k!==undefined);b[k]=b[k].add(eps);S1=S1.sub(eps.mul(c[k]));S2=S2.sub(eps.mul(c[k].pow(2)));tweak=true;assert(!S1.eq(Z))}
 const K=S2.sub(x.mul(S1));assert(K.n!==0n);const M=imod(K,B);
 let period=1;if(M>1n){let v=B%M;while(v!==1n){v=v*B%M;period++;assert(period<100000,"test modulus too large")}}
 let D=B**BigInt(period), d=q(2).mul(x).div(new Q(D));while(!d.abs().lt(eps)){D*=B**BigInt(period);d=q(2).mul(x).div(new Q(D))}
 const Del=d.sub(x), L=imod(Del,B);assert(unit(d,B)&&gcd(M,L)===1n&&modq(d,M)===modq(q(2).mul(x),M));
 let y,bt;
 const ry=modq(x.neg(),L);
 const f0=c0[j].mul(c0[j].sub(c0[i]));
 if(f0.n!==0n){
   y=coset(c0[j],L,ry,eps,B);const f=y.mul(y.sub(x));assert(f.n!==0n);bt=K.div(f);
 } else {
   const DD=x.pow(2).add(q(4).mul(K).div(b0[j]));assert(Z.lt(DD));
   // branch near the nominal zero or repeated clock
   const sgn=(x.n>0n?1:-1)*(c0[j].eq(Z)?-1:1);
   let grid=B;
   while(true){
      const a=sqrtFloor(DD,grid);const ybar=x.add(q(sgn).mul(a)).div(q(2));
      y=coset(ybar,L,ry,new Q(1n,grid),B);
      const f=y.mul(y.sub(x));
      if(f.n!==0n){bt=K.div(f);if(bt.sub(b0[j]).abs().lt(eps))break}
      grid*=B;
   }
 }
 const f=y.mul(y.sub(x)), rb=crt(modq(K.div(q(2).mul(x.pow(2))),L),L,1n%M,M), ML=M*L,
       tol0=d.mul(Del).abs().mul(eps).div(f.abs()),tol=tol0.lt(eps)?tol0:eps;
 b[j]=coset(bt,ML,rb,tol,B,true);
 const beta=K.sub(b[j].mul(f)).div(d.mul(Del));assert(ring(beta,B)&&beta.n!==0n&&beta.abs().lt(eps));
 assert(gcd(imod(b[j],B),imod(beta,B))===1n&&modq(b[j],M)===1n%M);
 // tune the two old row sums, keeping supported taps
 const ii=A0[i].findIndex(a=>a.n!==0n);assert(ii>=0&&ii<i);
 A[i][ii]=x.sub(sum(A[i].map((a,k)=>k===ii?Z:a)));
 A[j][i]=y.sub(sum(A[j].map((a,k)=>k===i?Z:a)));
 b[i]=S1.sub(b[j].mul(y)).sub(beta.mul(d)).div(x);
 b[0]=O.sub(beta).sub(sum(b.slice(1)));
 for(const row of A) row.push(Z);
 A.push(Array.from({length:N+1},(_,k)=>k===0?d:Z));b.push(beta);
 let C=clocks(A),E=q(1,6).sub(dot(b,A.map(row=>dot(row,C)))),T=E.div(x);
 assert(sum(b).eq(O)&&dot(b,C).eq(q(1,2))&&dot(b,C.map(a=>a.pow(2))).eq(q(1,3)));
 const dd=b[j].d*beta.d,m=b[j].n*(dd/b[j].d),n=beta.n*(dd/beta.d),[g,u,v]=egcd(m,n);
 assert(removeB(g,B)===1n);
 let de=T.mul(new Q(u*dd,g)),va=T.mul(new Q(v*dd,g));
 const tau=coset(va.div(b[j]),1n,0n,eps.div(O.add(b[j].abs()).add(beta.abs())),B);
 de=de.add(beta.mul(tau));va=va.sub(b[j].mul(tau));
 assert(va.abs().lt(eps)&&de.sub(T.div(b[j])).abs().lt(eps)&&b[j].mul(de).add(beta.mul(va)).eq(T));
 A[j][i]=A[j][i].add(de);A[j][0]=A[j][0].sub(de);
 A[N][i]=va;A[N][0]=d.sub(va);check(A,b);
 assert(clocks(A).every((c,k)=>c.eq(C[k]))&&A.flat().every(a=>ring(a,B))&&b.every(a=>ring(a,B)));
 let old=Z,newErr=beta.abs(),zeros=0,signChanges=0,maxDenBits=0;
 for(let k=0;k<N;k++){
    old=max(old,b[k].sub(b0[k]).abs());
    if(b0[k].eq(Z)&&!b[k].eq(Z)){assert(k===0||k===i);zeros++}
    if(b0[k].n!==0n&&b0[k].n*b[k].n<=0n)signChanges++;
    for(let l=0;l<N;l++){
       old=max(old,A[k][l].sub(A0[k][l]).abs());
       if(A0[k][l].eq(Z)&&!A[k][l].eq(Z)){assert(k===j&&l===0);zeros++}
       if(A0[k][l].n!==0n&&A0[k][l].n*A[k][l].n<=0n)signChanges++;
    }
 }
 for(const a of A[N])newErr=max(newErr,a.abs());
 for(const a of [...A.flat(),...b])maxDenBits=Math.max(maxDenBits,a.d.toString(2).length);
 assert(newErr.lt(q(2).mul(eps))&&zeros<=3);
 return {old,newErr,tweak,zeros,signChanges,maxDenBits,period,quadratic:f0.eq(Z),modulusM:M,modulusDelta:L}
}
function main(){
 const deg={A:[[Z,Z,Z,Z],[O,Z,Z,Z],[q(2,3),Z,Z,Z],[q(-1),O,Z,Z]],b:[q(1,12),Z,q(3,4),q(1,6)]};
 const rkA=from3(tab3(q(1,2),q(2),O)),rkB=from3(tab3(O,q(1,4),q(1,2)));
 // Half mixture sharing the origin; original strict rows are otherwise separate.
 const mix={A:Array.from({length:5},()=>Array(5).fill(Z)),b:Array(5).fill(Z)};
 for(const [t,map] of [[rkA,[0,1,2]],[rkB,[0,3,4]]])for(let k=0;k<3;k++){
   mix.b[map[k]]=mix.b[map[k]].add(t.b[k].div(q(2)));for(let l=0;l<k;l++)mix.A[map[k]][map[l]]=t.A[k][l]
 }
 const cases=[
  ["serial-unit-x",serial(q(9,16)),1,2,q(9,16),6n],
  ["serial-unit-x-base12",serial(q(9,16)),1,2,q(9,16),12n],
  ["serial-unit-x-base30",serial(q(9,16)),1,2,q(9,16),30n],
  ["serial-nonunit-x",serial(q(3,5)),1,2,q(16,27),6n],
  ["middle-zero",middle(q(5,12)),1,2,q(4,9),6n],
  ["middle-zero-negative-clock",middle(q(-1,2)),1,2,q(-1,2),6n],
  ["first-zero-third-clock",firstZero(q(1,3)),1,2,q(512,729),6n],
  ["repeated-clock",serial(q(2,3)),1,2,q(512,729),6n],
  ["zero-K-tweak",deg,1,3,O,6n],
  ["disjoint-mixture",mix,1,2,q(1,2),6n]
 ];
 let out=[],count=0,quadratic=0,ktweak=0,nonunitK=0,exactX=0,oldZeroActivations=0,maxDen=0;
 for(const [name,nom,i,j,x,B] of cases){
   check(nom.A,nom.b);const same=x.eq(clocks(nom.A)[i]);let last,ratioBound=0,mb=0,maxP=0;
   for(const n of [3,5,7,9]){
     const eps=O.div(new Q(B**BigInt(n))),r=repair(nom,i,j,x,B,eps);
     count++;if(r.quadratic)quadratic++;if(r.tweak)ktweak++;if(r.modulusM>1n)nonunitK++;if(same)exactX++;oldZeroActivations+=r.zeros;maxDen=Math.max(maxDen,r.maxDenBits);mb=Math.max(mb,r.maxDenBits);maxP=Math.max(maxP,r.period);
     assert(r.signChanges===0);
     // A generous exact finite-sample bound; not a precision theorem.
     const scale=eps.add(x.sub(clocks(nom.A)[i]).abs());assert(r.old.lt(q(1000).mul(scale)));
     last={errorNumeratorBits:r.old.n.toString(2).length,errorDenominatorBits:r.old.d.toString(2).length};
   }
   out.push({name,radix:String(B),sameUnitClock:same,maxProductResiduePeriod:maxP,maxDenominatorBits:mb,finalOldErrorSize:last});
 }
 return {status:"PASS",repairs:count,quadraticClockBranch:quadratic,zeroKCorrections:ktweak,nonunitKCongruences:nonunitK,exactNominalUnitClock:exactX,oldZeroActivations,maxDenominatorBits:maxDen,cases:out};
}
`;
console.log(JSON.stringify(new Function(prefix+body+"\nreturn main();")(),null,2));
