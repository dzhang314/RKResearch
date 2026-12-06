#!/usr/bin/env node
"use strict";
// Exact rational orthogonal-polynomial and local mixture checks.
const assert=(p,m="assertion failed")=>{if(!p)throw Error(m);};
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(a,b=1){a=BigInt(a);b=BigInt(b);assert(b!==0n);if(!a)return[0n,1n];let g=gcd(a,b)*(b<0n?-1n:1n);return[a/g,b/g];}
const z=Q(0),o=Q(1),add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),
      neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),
      mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),
      eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],
      cmp=(a,b)=>{let v=a[0]*b[1]-b[0]*a[1];return v<0n?-1:v>0n?1:0;},
      pos=a=>a[0]>0n,zero=a=>a[0]===0n,sm=a=>a.reduce(add,z),pr=a=>a.reduce(mul,o),
      str=a=>a[0]+"/"+a[1];
function pow(a,n){let b=o;for(let i=0;i<n;i++)b=mul(b,a);return b;}
const fact=n=>{let a=1n;for(let j=2n;j<=BigInt(n);j++)a*=j;return a;};
const binom=(n,j)=>fact(n)/(fact(j)*fact(n-j));
const I=(j,lambda=z)=>sub(Q(1,j+1),lambda);
function trim(a){a=a.slice();while(a.length>1&&zero(a.at(-1)))a.pop();return a;}
const pzero=a=>a.length===1&&zero(a[0]);
const mon=n=>[...Array(n).fill(z),o];
function padd(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||z,b[i]||z)));}
const pscale=(a,c)=>trim(a.map(v=>mul(v,c)));
const psub=(a,b)=>padd(a,pscale(b,Q(-1)));
const peq=(a,b)=>pzero(psub(a,b));
function pmul(a,b){let c=Array(a.length+b.length-1).fill(z);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=add(c[i+j],mul(a[i],b[j]));
 return trim(c);}
function peval(a,x){let v=z;for(let j=a.length-1;j>=0;j--)v=add(mul(v,x),a[j]);return v;}
const pintegral=(a,lambda)=>sm(a.map((v,j)=>mul(v,I(j,lambda))));
const inner=(a,b,lambda)=>pintegral(pmul(a,b),lambda);
function orthogonal(n,lambda=z){
 let G=[],h=[];
 for(let j=0;j<=n;j++){let p=mon(j);
   for(let i=0;i<j;i++)p=psub(p,pscale(G[i],div(inner(mon(j),G[i],lambda),h[i])));
   let v=inner(p,p,lambda);assert(pos(v),"positive moment Gram");
   for(let i=0;i<j;i++)assert(zero(inner(p,G[i],lambda)),"orthogonality");
   G.push(p);h.push(v);
 }return{G,h};
}
let U=orthogonal(13);
function beta(j){return div(U.h[j],U.h[j-1]);}
for(let j=0;j<=13;j++)assert(eq(U.h[j],Q(1n,BigInt(2*j+1)*binom(2*j,j)**2n)));
for(let j=1;j<=12;j++){
 assert(eq(beta(j),Q(j*j,4*(4*j*j-1))));
 assert(peq(pmul([Q(-1,2),o],U.G[j]),padd(U.G[j+1],pscale(U.G[j-1],beta(j)))));
 assert(eq(peval(U.G[j],o),Q(1n,binom(2*j,j))));
 if(j>=2)assert(cmp(beta(j),beta(j-1))<0);
}
console.log("PASS: shifted Legendre rational norms through degree13, recurrence and decreasing beta through degree12.");
function solve(A,rhs){
 let n=rhs.length,M=A.map((a,i)=>[...a,rhs[i]]);
 for(let j=0;j<n;j++){let p=j;while(p<n&&zero(M[p][j]))p++;assert(p<n,"singular system");
   [M[j],M[p]]=[M[p],M[j]];let d=M[j][j];for(let h=j;h<=n;h++)M[j][h]=div(M[j][h],d);
   for(let i=0;i<n;i++)if(i!==j){let v=M[i][j];if(!zero(v))for(let h=j;h<=n;h++)M[i][h]=sub(M[i][h],mul(v,M[j][h]));}
 }return M.map(a=>a[n]);
}
function prem(a,b){
 let r=trim(a);
 while(!pzero(r)&&r.length>=b.length){
   let n=r.length-b.length,d=div(r.at(-1),b.at(-1));
   r=psub(r,[...Array(n).fill(z),...pscale(b,d)]);
 }return r;
}
function sturmCount(P,a,b){
 let der=trim(P.slice(1).map((v,i)=>mul(v,Q(i+1)))),S=[P,der];
 while(!pzero(S.at(-1))){let r=prem(S.at(-2),S.at(-1));if(pzero(r))break;S.push(pscale(r,Q(-1)));}
 function changes(x){let ss=S.map(p=>cmp(peval(p,x),z)).filter(v=>v!==0);
   return ss.slice(1).filter((v,i)=>v!==ss[i]).length;}
 assert(!zero(peval(P,a))&&!zero(peval(P,b)));
 return changes(a)-changes(b);
}
function quadMoments(P,k,lambda,max){
 let q=Array.from({length:2*k-1},(_,j)=>I(j,lambda));
 for(let n=2*k-1;n<=max;n++)q[n]=neg(sm(P.slice(0,k).map((a,j)=>mul(a,q[n-k+j]))));
 return q;
}
function alphaNodes(k){
 let b=beta(k),mx=Q(k,2*(2*k-1)),a1=div(b,mx),a2=null;
 assert(cmp(pow(a1,2),b)<0&&cmp(pow(mx,2),b)>0);
 for(let j=1;j<1000;j++){let a=Q(j,1000);if(cmp(pow(a,2),b)>0&&cmp(a,mx)<0){a2=a;break;}}
 assert(a2);return [a1,neg(a1),a2,neg(a2)];
}
let qc=0,normChecks=0;
for(let k=2;k<=8;k++){
 let al=alphaNodes(k);
 for(let lambda of [z,Q(1,100000000),Q(1,1000000)]){
   let {G,h}=orthogonal(k+1,lambda),P=al.map(a=>padd(G[k],pscale(G[k-1],a))),
       qs=P.map(p=>quadMoments(p,k,lambda,2*k+2));
   for(let p of P)assert(sturmCount(p,z,o)===k,"simple interior quasi-Gauss roots");
   let eqs=[al.map(()=>o)];
   for(let j=2*k-1;j<=2*k+1;j++)eqs.push(qs.map(q=>sub(q[j],I(j,lambda))));
   let w=solve(eqs,[o,z,z,z]);assert(w.every(pos),"positive alpha mixture");
   for(let j=0;j<=2*k+1;j++){assert(eq(sm(qs.map((q,i)=>mul(w[i],q[j]))),I(j,lambda)));qc++;}
   if(zero(lambda)){
     assert(zero(sm(al.map((a,i)=>mul(w[i],a))))&&eq(sm(al.map((a,i)=>mul(w[i],pow(a,2)))),beta(k)));
     for(let i=0;i<al.length;i++){
       let a=al[i], q=qs[i],
           norm=sm(pmul(G[k+1],G[k+1]).map((v,j)=>mul(v,q[j]))),
           pred=add(mul(h[k-1],pow(sub(pow(a,2),beta(k)),2)),
                    mul(mul(pow(a,2),pow(beta(k-1),2)),h[k-2]));
       assert(eq(norm,pred),"orthogonal norm obstruction identity");normChecks++;
     }
   }
 }
}
console.log("PASS: "+qc+" exact quasi-Gauss averaged moments, k=2..8 and three lambda values; 84 exact Sturm root counts; "+normChecks+" norm-square identities.");

// Explicit rational two-node perturbation for k=2.
function centeredMoment(j,lambda,mu){
 let mass=sub(o,lambda);
 return div(sm(Array.from({length:j+1},(_,l)=>mul(mul(Q(binom(j,l)),pow(neg(mu),j-l)),I(l,lambda)))),mass);
}
const offsets=[Q(-1,5),Q(-5,12),Q(-7,40),Q(-10,21)];
let rationalChecks=0;
for(let lambda of [z,Q(1,100000000),Q(1,1000000),Q(1,10000)]){
 let mass=sub(o,lambda),mu=div(I(1,lambda),mass),
     v=centeredMoment(2,lambda,mu),m3=centeredMoment(3,lambda,mu),
     m4=centeredMoment(4,lambda,mu),m5=centeredMoment(5,lambda,mu),
     E1=div(m3,v),E2=div(sub(m4,pow(v,2)),v),
     E3=div(sub(m5,mul(mul(Q(2),pow(v,2)),E1)),v);
 let rule=offsets.map(u=>{
   let w=div(neg(v),u),s=add(u,w),X=[add(mu,u),add(mu,w)],
       W=[mul(mass,div(w,sub(w,u))),mul(mass,div(neg(u),sub(w,u)))];
   assert(X.every(x=>pos(x)&&cmp(x,o)<0)&&W.every(pos));return{s,X,W};
 });
 let mix=solve(Array.from({length:4},(_,j)=>rule.map(r=>pow(r.s,j))),[o,E1,E2,E3]);
 assert(mix.every(pos));
 function moment(r,j){return sm(r.X.map((x,i)=>mul(r.W[i],pow(x,j))));}
 for(let r of rule)for(let j=0;j<=2;j++)assert(eq(moment(r,j),I(j,lambda)));
 function rec(rem,start,mon){
   let actual=sm(rule.map((r,i)=>mul(mix[i],pr(mon.map(j=>moment(r,j)))))),
       target=pr(mon.map(j=>I(j,lambda)));
   assert(eq(actual,target),"rational grade6 weighted moment");rationalChecks++;
   for(let j=start;j+1<=rem;j++)rec(rem-j-1,j,[...mon,j]);
 }
 rec(6,0,[]);
}
let a=Q(1,12),Es2=Q(1,15),
    Es4=div(sub(sub(Q(1,448),mul(mul(Q(3),pow(a,2)),Es2)),pow(a,3)),a);
assert(eq(Es4,Q(1,315))&&cmp(Es4,pow(Es2,2))<0);
// A rational, positive, exact degree-six output rule, with next failure.
const X=[Q(1,40),Q(1,8),Q(3,10),Q(1,2),Q(7,10),Q(7,8),Q(49,50)];
let w=solve(Array.from({length:7},(_,j)=>X.map(x=>pow(x,j))),Array.from({length:7},(_,j)=>I(j)));
assert(w.every(pos));let residual=sub(mul(Q(8),sm(X.map((x,i)=>mul(w[i],pow(x,7))))),o);
assert(!zero(residual));
console.log("PASS: "+rationalChecks+" exact rational k2 grade6 weighted-moment checks; local grade7 variance obstruction; positive rational output next residual "+str(residual)+".");
