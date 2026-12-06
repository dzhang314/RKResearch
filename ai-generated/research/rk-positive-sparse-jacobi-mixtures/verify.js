// Exact certificate for the positive sparse Jacobi mixtures.
// Run with node verify.js. No dependencies.
(function(emit) {
"use strict";
function check(ok,msg){if(!ok)throw Error(msg)}
// Polynomial arithmetic over the integers, in u=n-3.
const P=x=>Array.isArray(x)?x:[BigInt(x)];
function trim(a){while(a.length>1&&a.at(-1)===0n)a.pop();return a}
function add(a,b){a=P(a);b=P(b);return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)))}
function neg(a){return P(a).map(x=>-x)}
function sub(a,b){return add(a,neg(b))}
function mul(...xs){let a=[1n];for(let b of xs){b=P(b);let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];a=trim(c)}return a}
function pow(a,n){return mul(...Array(n).fill(a))}
function det(A){if(A.length===1)return P(A[0][0]);let s=[0n];for(let j=0;j<A.length;j++)s=add(s,mul(j%2?-1:1,A[0][j],det(A.slice(1).map(r=>r.filter((_,i)=>i!==j)))));return s}
function trans(cs){return cs[0].map((_,i)=>cs.map(r=>r[i]))}
const n=[3n,1n],R=pow(sub(n,1),2),B=pow(n,2),C=pow(add(n,1),2),D=pow(add(n,2),2);
const den=x=>sub(mul(16,x),4);
const dr=den(R),db=den(B),dc=den(C),dd=den(D),dz=mul(80,sub(mul(4,n),2)),S=3200n**2n;
const pairs=[[3,5],[39,26],[13,30],[9,39]];
// z=Z/dz, s^2=w/S. For the even rows common positive denominators are
// dz*db, dz^2*S*db^2*dc, dz^3*S^2*db^3*dc^2*dd*dr.
function local([i,j]){
 let Z=mul(i,n),w=BigInt((40-i)*j)**2n;
 let v=add(add(add(mul(Z,w*w,pow(dz,2),dr),mul(3,pow(Z,2),w,dz,S,dr)),mul(pow(Z,3),S*S,dr)),mul(R,pow(Z,2),dz,S*S));
 return [P(1),mul(Z,db),mul(add(mul(pow(Z,2),S),mul(Z,w,dz)),pow(db,2),dc),mul(v,pow(db,3),pow(dc,2),dd)];
}
const target=[P(1),mul(B,dz),mul(add(mul(pow(B,2),dc),mul(B,C,db)),pow(dz,2),S),
mul(add(add(add(add(mul(pow(B,3),pow(dc,2),dd,dr),mul(2,pow(B,2),C,db,dc,dd,dr)),mul(B,pow(C,2),pow(db,2),dd,dr)),mul(B,C,D,pow(db,2),dc,dr)),mul(R,pow(B,2),db,pow(dc,2),dd)),pow(dz,3),S*S)];
const cols=pairs.map(local),dets=[det(trans(cols))];
for(let j=0;j<4;j++)dets.push(det(trans(cols.map((c,i)=>i===j?target:c))));
for(const f of dets)check(f.length===29&&f.every(x=>x>0n),"uniform even positive coefficient certificate");
// Odd rank rows (1, r, r^2-z^2+2*rho*z), denominator-cleared.
function odd([i,j]){
 let Z=mul(i,n),w=BigInt((40-i)*j)**2n;
 return [P(1),add(mul(w,dz),mul(2,Z,S)),add(add(add(mul(w*w,pow(dz,2),dr),mul(4,Z,w,dz,S,dr)),mul(3,pow(Z,2),S*S,dr)),mul(2,R,Z,dz,S*S))];
}
const oddds=[];
for(let i=0;i<4;i++)oddds.push(det(trans(pairs.filter((_,j)=>i!==j).map(odd))));
for(let i=0;i<4;i++)check(oddds[i].length===6&&oddds[i].every(x=>i<2?x>0n:x<0n),"uniform odd rank");
emit({uniform:{nMin:3,evenDeterminants:5,degree:28,positiveCoefficients:145,oddDeterminants:4,oddDegree:5,oddSigns:["++++++","++++++","------","------"]}});

// Exact rational arithmetic for independent finite Jacobi-path replays.
class Q {
 constructor(a,b=1){a=BigInt(a);b=BigInt(b);if(!b)throw Error("den");if(b<0n){a=-a;b=-b}let g=Q.gcd(a<0n?-a:a,b);this.n=a/g;this.d=b/g;}
 static gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
 add(x){x=Q.of(x);return new Q(this.n*x.d+x.n*this.d,this.d*x.d)}
 sub(x){x=Q.of(x);return new Q(this.n*x.d-x.n*this.d,this.d*x.d)}
 mul(x){x=Q.of(x);return new Q(this.n*x.n,this.d*x.d)}
 div(x){x=Q.of(x);return new Q(this.n*x.d,this.d*x.n)}
 pow(i){return new Q(this.n**BigInt(i),this.d**BigInt(i))}
 static of(x){return x instanceof Q?x:new Q(x)}
 eq(x){return this.sub(x).n===0n}
 toString(){return this.d===1n?String(this.n):this.n+"/"+this.d}
}
const q=(a,b)=>new Q(a,b);
function solve(A,b){
 let a=A.map((r,i)=>r.slice().concat([b[i]])),n=a.length;
 for(let i=0;i<n;i++){
   let j=i;while(j<n&&!a[j][i].n)j++;
   check(j<n,"singular");
   [a[i],a[j]]=[a[j],a[i]];let d=a[i][i];for(let l=i;l<=n;l++)a[i][l]=a[i][l].div(d);
   for(let j=0;j<n;j++)if(j!==i){let d=a[j][i];for(let l=i;l<=n;l++)a[j][l]=a[j][l].sub(d.mul(a[i][l]));}
 }
 return a.map(r=>r[n])
}
const beta=j=>q(BigInt(j)**2n,4n*(4n*BigInt(j)**2n-1n));
const mu=j=>j%2?q(0):q(1,2n**BigInt(j)*BigInt(j+1));
function paths(k,z,s,N){
 let x=Array.from({length:k},(_,i)=>q(i===0?1:0)),out=[x[0]];
 const bs=Array.from({length:k},(_,i)=>i===k-1?z:i===0?q(0):beta(i));
 for(let d=1;d<=N;d++){
   let y=Array.from({length:k},()=>q(0));
   for(let i=0;i<k;i++){
     if(i+1<k)y[i+1]=y[i+1].add(x[i]);
     if(i>0)y[i-1]=y[i-1].add(bs[i].mul(x[i]));
     if(i===k-1)y[i]=y[i].add(s.mul(x[i]));
   }
   x=y;out.push(x[0]);
 }
 return out;
}
let finiteChecks=0;
for(let k=4;k<=20;k++){
 const a=q(2*(2*k-3),k-1);
 const ps=pairs.map(([i,j])=>[q(i).div(a.mul(80)),q((40-i)*j,3200)]);
 for(const [z,s] of ps)check(z.n>0n&&q(1,2).sub(s).sub(a.mul(z)).n>0n,"spectral interior");
 const ms=ps.map(([z,s])=>paths(k,z,s,2*k+3));
 const deg=[0,2*k-2,2*k,2*k+2],theta=solve(deg.map(j=>ms.map(m=>m[j])),deg.map(mu));
 check(theta.every(w=>w.n>0n),"finite positive probability");
 // Independent moment check from actual tridiagonal multiplication.
 for(let j=0;j<=2*k+3;j++){
   let y=q(0);
   for(let a=0;a<4;a++)y=y.add(theta[a].mul(ms[a][j].add(paths(k,ps[a][0],ps[a][1].mul(-1),j)[j])).div(2));
   check(y.eq(mu(j)),"finite uniform moment");finiteChecks++;
 }
 // Compare the moment-system solution to the tail system (12).
 const r=beta(k-2),b=beta(k-1),c=beta(k),d=beta(k+1);
 const tail=ps.map(([z,s])=>[q(1),z,z.mul(z.add(s.pow(2))),z.mul(s.pow(4).add(z.mul(s.pow(2)).mul(3)).add(z.pow(2))).add(r.mul(z.pow(2)))]);
 const tar=[q(1),b,b.mul(b.add(c)),b.mul(b.pow(2).add(b.mul(c).mul(2)).add(c.pow(2)).add(c.mul(d))).add(r.mul(b.pow(2)))];
 const tw=solve(trans(tail),tar);
 check(tw.every((w,i)=>w.eq(theta[i])),"tail vs path exact");
 const oddDegrees=[2*k-1,2*k+1,2*k+3];
 // Invertible first-three odd columns; solve with any fixed right side.
 solve(oddDegrees.map(j=>ms.slice(0,3).map(m=>m[j])),[q(1),q(0),q(0)]);
 check(4*k-2>2*k+4,"weighted high factor budget");
}
emit({finiteJacobi:{kMin:4,kMax:20,exactMoments:finiteChecks,tailEqualsPath:17,oddRank:17}});

// k=3: independent recurrence and exact four probabilities.
const v=q(1,12),params=[[q(1,20),q(4,15)],[q(3,40),q(1,5)],[q(2,15),q(0)],[q(1,30),q(23,60)]];
function moments(z,s,N=8) {
 const b=v.add(z),m=[q(1),q(0),v];
 for(let j=3;j<=N;j++)m.push(s.mul(m[j-1]).add(b.mul(m[j-2])).sub(s.mul(v).mul(m[j-3])));
 return m;
}
const M=params.map(([z,s])=>{
 check(z.n>0n&&q(1,2).sub(s).sub(z.mul(3)).n>0n,"k3 interior");
 const b=v.add(z),m=moments(z,s);
 check(m[4].eq(v.mul(b))&&m[5].eq(v.mul(z).mul(s))&&
 m[6].eq(v.mul(b.pow(2).add(z.mul(s.pow(2)))))&&
 m[7].eq(v.mul(z).mul(s).mul(b.mul(2).add(s.pow(2))))&&
 m[8].eq(v.mul(b.pow(3).add(z.mul(s.pow(2)).mul(b.mul(3).sub(v).add(s.pow(2)))))),"k3 formulas");
 check(m.every((x,j)=>x.eq(paths(3,z,s,8)[j])),"k3 path");
 return m;
});
const degrees=[0,4,6,8],weights=solve(degrees.map(j=>M.map(m=>m[j])),degrees.map(mu));
check(weights.every(w=>w.n>0n),"k3 positive probabilities");
for(let j=0;j<=8;j++){
 let x=q(0);for(let i=0;i<4;i++){const [z,s]=params[i];x=x.add(weights[i].mul(M[i][j].add(moments(z,s.mul(-1))[j])).div(2))}
 check(x.eq(mu(j)),"k3 exact average");
}
const oddratios=[0,1].map(i=>M[i][7].div(M[i][5]));
check(!oddratios[0].eq(oddratios[1]),"k3 odd rank");
emit({k3:{weights:weights.map(String),oddRatios:oddratios.map(String),exactMoments:9}});

// Concrete rational k=3 node approximation preserving low moments.
// These are first two centered nodes; the third is constructed exactly.
const firstTwo=[[q(-1,3),q(14725,100000)],[q(-36288,100000),q(9901,100000)],
[q(-46547,100000),q(0)],[q(-31358,100000),q(20863,100000)]];
function im(j,lam){return mu(j).sub(lam.mul(q(1,2).pow(j)))}
function rule(pair,lam){
 const [a,b]=pair,sum=a.add(b),prod=a.mul(b);
 const den=im(2,lam).sub(sum.mul(im(1,lam))).add(prod.mul(im(0,lam)));
 const num=im(3,lam).sub(sum.mul(im(2,lam))).add(prod.mul(im(1,lam)));
 const c=num.div(den),nodes=[a,b,c];
 check(nodes.every(t=>t.add(q(1,2)).n>0n&&q(1,2).sub(t).n>0n),"rational interior");
 check(!a.eq(b)&&!a.eq(c)&&!b.eq(c),"distinct rational nodes");
 const w=solve([0,1,2].map(j=>nodes.map(t=>t.pow(j))),[0,1,2].map(j=>im(j,lam)));
 check(w.every(t=>t.n>0n),"rational local positive weights");
 const m=Array.from({length:9},(_,j)=>nodes.reduce((s,t,i)=>s.add(w[i].mul(t.pow(j))),q(0)));
 for(let j=0;j<=3;j++)check(m[j].eq(im(j,lam)),"rational low exact");
 return {nodes,w,m};
}
const zero=q(0),r0=firstTwo.map(p=>rule(p,zero)),
tw=solve(degrees.map(j=>r0.map(r=>r.m[j])),degrees.map(mu));
check(tw.every(w=>w.n>0n),"rational mixture positive");
const seven=[firstTwo[0],firstTwo[0].map(t=>t.mul(-1)),firstTwo[1],firstTwo[1].map(t=>t.mul(-1)),firstTwo[2],firstTwo[3],firstTwo[3].map(t=>t.mul(-1))];
const theta0=[tw[0].div(2),tw[0].div(2),tw[1].div(2),tw[1].div(2),tw[2],tw[3].div(2),tw[3].div(2)];
check(theta0.reduce((a,x)=>a.add(x),q(0)).eq(1),"mass");
function checkmix(rules,theta,lam){
 check(theta.every(w=>w.n>0n),"all probabilities positive");
 check(theta.reduce((a,x)=>a.add(x),q(0)).eq(1),"mixture mass");
 for(let j=0;j<=8;j++){
 const x=rules.reduce((s,r,i)=>s.add(theta[i].mul(r.m[j])),q(0));
 check(x.eq(im(j,lam)),"rational all moment average");
 }
}
const rs0=seven.map(p=>rule(p,zero));checkmix(rs0,theta0,zero);
// Keep the first probability fixed and solve six affine equations for
// the other six under a small rational common-diagonal perturbation.
const high=[4,5,6,7,8],lam=q(1,1000000),rsl=seven.map(p=>rule(p,lam));
const mat=rs=>[rs.slice(1).map(()=>q(1)),...high.map(j=>rs.slice(1).map(r=>r.m[j]))];
const rhs=(rs,l)=>[q(1).sub(theta0[0]),...high.map(j=>im(j,l).sub(theta0[0].mul(rs[0].m[j])))];
check(solve(mat(rs0),rhs(rs0,zero)).every((w,i)=>w.eq(theta0[i+1])),"rational full affine rank");
const thetal=[theta0[0],...solve(mat(rsl),rhs(rsl,lam))];checkmix(rsl,thetal,lam);
emit({rationalK3:{rules:7,uniformMoments:9,perturbedMoments:9,lambda:String(lam),fullAffineDimension:5}});
})(typeof text==="function"?text:x=>console.log(JSON.stringify(x)));
