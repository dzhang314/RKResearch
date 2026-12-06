"use strict";
// Exact rational certificate for the four-predecessor positive ERK upper.
const abs = a => a < 0n ? -a : a;
function gcd(a,b) { a=abs(a); b=abs(b); while (b) [a,b]=[b,a%b]; return a; }
function q(a,b=1n) {
  a=BigInt(a); b=BigInt(b); if (!b) throw Error("zero denominator");
  if (b<0n) {a=-a;b=-b;} const d=gcd(a,b); return [a/d,b/d];
}
const zero=q(0), one=q(1), minus=x=>[-x[0],x[1]];
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>add(a,minus(b)), mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const min=(a,b)=>sub(a,b)[0]<=0n?a:b;
function pow(a,n) {let x=one; while(n--) x=mul(x,a); return x;}
function choose(n,k) {let x=1n;for(let i=1;i<=k;i++) x=x*BigInt(n-i+1)/BigInt(i);return x;}
function assert(x,why) {if(!x) throw Error(why);}
const mono=(i,j,c=one)=>new Map(c[0]?[[i+","+j,c]]:[]);
const constp=c=>mono(0,0,c);
const z=mono(1,0), t=mono(0,1);
function sum2(a,b) {
 const p=new Map(a);
 for(const [k,v] of b){const x=add(p.get(k)||zero,v);if(x[0])p.set(k,x);else p.delete(k);}
 return p;
}
function scale(a,c){return new Map([...a].map(([k,v])=>[k,mul(v,c)]).filter(([k,v])=>v[0]));}
function prod2(a,b) {
 let p=new Map();
 for(const [k,v]of a)for(const [l,w]of b){
   const [i,j]=k.split(",").map(Number), [r,s]=l.split(",").map(Number);
   p=sum2(p,mono(i+r,j+s,mul(v,w)));
 }
 return p;
}
const sum=(...xs)=>xs.reduce(sum2,new Map()), prod=(...xs)=>xs.reduce(prod2,constp(one));
function ppower(a,n){let r=constp(one);while(n--)r=prod2(r,a);return r;}
const sq=a=>ppower(a,2), negp=a=>scale(a,q(-1));
function subst(p,X,Y) {
 return sum(...[...p].map(([k,v])=>{const[i,j]=k.split(",").map(Number);return scale(prod(ppower(X,i),ppower(Y,j)),v);}));
}
const beta=j=>q(j*j,4*(4*j*j-1));
const [eta,rho,B,C,D,E]=Array.from({length:6},(_,i)=>beta(i+1));
const y=sum(z,constp(minus(B))), L=sum(t,y,constp(minus(C)));
const N3=z;
const N4=sum(prod(z,t),sq(y));
const N5=sum(prod(z,sq(L)),prod(t,z,z),scale(sq(y),rho));
const N6=sum(prod(z,t,sq(sum(t,scale(z,q(2)),constp(minus(add(add(B,C),D)))))),
  sq(sum(prod(z,L),scale(y,sub(rho,D)))),scale(prod(t,z,z),rho),scale(sq(y),mul(rho,eta)));
const P=sum(scale(N6,div(one,mul(mul(B,C),mul(D,E)))),
  scale(N5,div(q(-1,2),mul(mul(B,C),D))),scale(N4,div(q(-1,4),mul(B,C))),scale(N3,div(q(-1,4),B)));
const expected={"0,0":q(15779,25000),"1,0":q(-1161559,22500),"1,1":q(1326969,500),
"1,2":q(-637098,25),"1,3":q(308308,5),"2,0":q(785813,500),"2,1":q(-1602986,25),
"2,2":q(308308),"3,0":q(-1294678,75),"3,1":q(1849848,5),"4,0":q(308308,5)};
assert(P.size===Object.keys(expected).length,"coefficient count");
for(const[k,v]of Object.entries(expected))assert(sub(P.get(k)||zero,v)[0]===0n,"expanded polynomial "+k);
// Both unbounded strips have nonnegative power coefficients and strictly positive constants.
for(const[Z,T]of [[q(1,8),zero],[zero,q(1,2)]]){
 const p=subst(P,sum(z,constp(Z)),sum(t,constp(T)));
 assert([...p.values()].every(c=>c[0]>=0n),"tail coefficient");
 assert(p.get("0,0")[0]>0n,"tail constant");
}
// Tensor Bernstein coefficients on 0<=z<=1/8, 0<=t<=1/2, bidegree (4,3).
const bern=Array.from({length:5},(_,i)=>Array.from({length:4},(_,j)=>{
 let c=zero;
 for(let a=0;a<=i;a++)for(let b=0;b<=j;b++){
   const w=q(choose(i,a)*choose(j,b),choose(4,a)*choose(3,b));
   c=add(c,mul(mul(mul(P.get(a+","+b)||zero,pow(q(1,8),a)),pow(q(1,2),b)),w));
 }
 return c;
}));
function split(a) {
 const lo=[],hi=[];
 while(a.length>1){
   lo.push(a[0]);hi.push(a.at(-1));
   a=a.slice(1).map((x,i)=>mul(add(x,a[i]),q(1,2)));
 }
 return [[...lo,a[0]],[a[0],...hi.reverse()]];
}
const transpose=b=>b[0].map((_,j)=>b.map(row=>row[j]));
function split2(b,axis){
 if(axis===0)return split2(transpose(b),1).map(transpose);
 const parts=b.map(split);
 return [parts.map(x=>x[0]),parts.map(x=>x[1])];
}
let leaves=0,maxDepth=0,smallest=null;
function check(b,depth=0){
 const m=b.flat().reduce(min);
 if(m[0]>0n){leaves++;maxDepth=Math.max(maxDepth,depth);smallest=smallest===null?m:min(smallest,m);return;}
 assert(depth<10,"unproved cell");
 for(const child of split2(b,depth%2))check(child,depth+1);
}
check(bern);
assert(leaves===40 && maxDepth===8,"certificate shape");
assert(sub(smallest,q(34135789,58982400000))[0]===0n,"minimum coefficient");
const receipt="PASS: exact expansion, two positive tails, "+leaves+
 " Bernstein leaves (maximum depth "+maxDepth+"), minimum coefficient "+smallest.join("/")+".";
if(typeof text==="function")text(receipt);else console.log(receipt);
