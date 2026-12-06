
"use strict";
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("division");if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
const z=q(0),o=q(1),add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const aq=a=>q(abs(a[0]),a[1]),gt=(a,b)=>sub(a,b)[0]>0n,maxq=(a,b)=>gt(a,b)?a:b;
const assert=(x,m)=>{if(!x)throw Error(m)};
const fact=n=>{let f=1n;for(let j=2;j<=n;j++)f*=BigInt(j);return f};
const C=c=>new Map(c[0]?[[0,c]]:[]),L=(...terms)=>new Map(terms.filter(([e,c])=>c[0]));
function pa(a,b){let p=new Map(a);for(let[e,c]of b){let t=add(p.get(e)||z,c);if(t[0])p.set(e,t);else p.delete(e)}return p}
function sm(a,c,e=0){let p=new Map();for(let[j,v]of a){let w=mul(v,c);if(w[0])p.set(j+e,w)}return p}
function pm(a,b){let p=new Map();for(let[i,x]of a)for(let[j,y]of b)p=pa(p,L([i+j,mul(x,y)]));return p}
function eq(a,b){return !pa(a,sm(b,q(-1))).size}
function pp(a,n){let r=C(o);while(n--)r=pm(r,a);return r}
function evalP(p,M){let v=z;for(let[e,c]of p){let m=q(BigInt(M)**BigInt(Math.abs(e)));if(e<0)m=div(o,m);v=add(v,mul(c,m))}return v}
function threshold(p){
 if(!p.size)return z;
 let h=Math.max(...p.keys()),low=z;for(let[e,c]of p)if(e<h)low=add(low,aq(c));return div(low,aq(p.get(h)));
}
// Each row gives predecessor index, coefficient times M^exponent, and b.
// Empty rows are the single origin; indices are zero-based.
const rows=[
 [],
 [[0,o,0]],[[1,o,0]],[[2,o,0]],
 [[0,q(1,2),1]],[[0,o,1]],[[0,q(2),1]],[[0,q(3,2),1]],[[0,q(3),1]],
 [[0,q(1,3),1]],[[9,q(1,2),1]],[[5,o,1]],[[0,q(4,3),1]],[[12,q(2),1]],[[6,q(2),1]]
];
const b=[
 L([0,q(1,2)],[-2,q(1,3)],[-3,q(-1,18)]),
 C(q(1,3)),C(q(1,8)),C(q(1,24)),
 L([-2,q(-5,3)],[-3,q(5,6)]),L([-2,q(13,6)],[-3,q(-2,3)]),
 L([-2,q(-2,3)],[-3,q(17,96)]),L([-2,q(-1,3)],[-3,q(1,9)]),
 L([-2,q(1,6)],[-3,q(-1,18)]),new Map(),
 L([-3,q(-1,2)]),L([-3,q(1,6)]),new Map(),L([-3,q(1,32)]),L([-3,q(-1,24)])
];
const n=rows.length;
assert(n===15&&b.length===n,"table size");
let signatures=new Set(),collision=z;
for(let i=0;i<n;i++){
 const row=rows[i];assert(row.length<=1,"row cap");
 if(row.length)assert(row[0][0]<i&&row[0][1][0]>0n,"explicit positive entry");
 let key=row.map(([j,c,e])=>j+":"+c.join("/")+":"+e).join(";");
 assert(!signatures.has(key),"duplicate symbolic stage");signatures.add(key);
}
for(const a of rows)for(const c of rows)if(a.length&&c.length&&a[0][2]===0&&c[0][2]===1)collision=maxq(collision,div(a[0][1],c[0][1]));
assert(!sub(collision,q(3))[0],"coefficient collision threshold");
const live=new Set();function visit(i){if(live.has(i))return;live.add(i);for(const[j]of rows[i])visit(j)}
b.forEach((p,i)=>{if(p.size){assert(gt(q(3),threshold(p)),"weight sign threshold");visit(i)}});
assert(live.size===n,"dead stage");
const Av=v=>rows.map(r=>r.length?sm(v[r[0][0]],r[0][1],r[0][2]):new Map());
function vA(v){
 let w=Array.from({length:n},()=>new Map());
 for(let i=0;i<n;i++)for(let[j,a,e]of rows[i])w[j]=pa(w[j],sm(v[i],a,e));
 return w;
}
const dot=(a,b)=>a.reduce((s,x,i)=>pa(s,pm(x,b[i])),new Map());
const onev=Array.from({length:n},()=>C(o)),c=Av(onev),Ac=Av(c),cp=m=>c.map(a=>pp(a,m));
const expr=[onev,c,cp(2),Ac,cp(3),c.map((a,i)=>pm(a,Ac[i])),Av(cp(2)),Av(Ac)];
const fs=[1,2,3,6,4,8,12,24];
for(let i=0;i<expr.length;i++)assert(eq(sm(dot(b,expr[i]),q(fs[i])),C(o)),"exact tree "+i);
let next=onev;for(let i=0;i<4;i++)next=Av(next);assert(!dot(b,next).size,"next chain zero");
let maxT=collision;
function ap(p){
 if(!p.size)return p;
 maxT=maxq(maxT,threshold(p));
 let h=Math.max(...p.keys());return p.get(h)[0]>0n?p:sm(p,q(-1));
}
const vs=[onev],ls=[b];
for(let j=1;j<4;j++){vs.push(Av(vs[j-1]));ls.push(vA(ls[j-1]));}
let cond=[];
for(let j=1;j<=4;j++){
 let v=new Map();
 for(let i=0;i<n;i++)v=pa(v,ap(pm(b[i],vs[j-1][i])));
 if(j>1)for(let i=0;i<n;i++)for(let[k,a,e]of rows[i]){
   let d=new Map();for(let l=0;l<=j-2;l++)d=pa(d,pm(ls[l][i],vs[j-2-l][k]));
   v=pa(v,ap(sm(d,a,e)));
 }
 cond.push(pa(sm(v,q(fact(j))),C(q(-j))));
}
const expected=[
 L([-2,q(16,3)],[-3,q(-167,144)]),
 L([-1,q(64,3)],[-2,q(-29,6)]),
 L([-1,q(9)]),new Map()
];
for(let i=0;i<4;i++)assert(eq(cond[i],expected[i]),"signed chain polynomial "+i);
let bush=sm(b.reduce((s,a,i)=>pa(s,ap(pm(a,pp(c[i],3)))),new Map()),q(16));
assert(eq(bush,L([1,q(640,3)],[0,q(-44)])),"nonlinear signed Jacobian");
assert(!gt(maxT,q(3)),"relative derivative sign threshold");
for(const j of [0,2,3]){
 let d=pa(cond[1],sm(cond[j],q(-1)));assert(d.size&&d.get(Math.max(...d.keys()))[0]>0n&&gt(q(3),threshold(d)),"eta maximum");
}
const receipts=["PASS: 15 row-one stages, no identical profile or dead stage for M>3, all eight tree weights as Laurent identities; next chain zero. All signed derivative signs stable for M>3 and exact formulas verified."];
for(const M of [4,16,256,1048576])receipts.push("M="+M+": eta="+evalP(cond[1],M).join("/")+", nonlinear bush condition="+evalP(bush,M).join("/")+".");
const receipt=receipts.join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
