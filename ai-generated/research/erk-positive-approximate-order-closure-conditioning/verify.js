
"use strict";
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function q(a,b=1n){a=BigInt(a);b=BigInt(b);if(!b)throw Error("division by zero");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const zero=q(0),one=q(1),pow=(a,n)=>{let r=one;while(n--)r=mul(r,a);return r};
const equal=(a,b)=>sub(a,b)[0]===0n;
const assert=(b,msg)=>{if(!b)throw Error(msg)};
function example(L){
 const theta=q(1,3n*(4n*L*L-1n));
 // Construct physical 13-stage row-one tableau; parent index, coefficient.
 const pred=[-1],a=[zero],b=[q(1,6)];
 for(const[x,B]of [[q(1,2),q(2,3)],[one,q(1,6)]]){
   for(const[xi,prob]of [[q(1,2),sub(one,theta)],[q(L),theta]]){
     let j=pred.length,center=mul(x,xi);
     pred.push(0,j,j+1);a.push(mul(center,q(1,2)),center,x);
     b.push(zero,zero,mul(B,prob));
   }
 }
 const c=a.slice(),v=Array(a.length).fill(one),A=x=>a.map((w,i)=>pred[i]<0?zero:mul(w,x[pred[i]]));
 const cp=n=>c.map(x=>pow(x,n)),dot=x=>b.reduce((s,w,i)=>add(s,mul(w,x[i])),zero),
       Ac=A(c),CAc=c.map((x,i)=>mul(x,Ac[i]));
 const weights=[dot(v),dot(c),dot(cp(2)),dot(Ac),dot(cp(3)),dot(CAc),dot(A(cp(2))),dot(A(Ac))];
 const fs=[1,2,3,6,4,8,12,24],delta=q(1,3n*(2n*L+1n));
 const residuals=weights.map((w,i)=>sub(mul(q(fs[i]),w),one));
 for(let i=0;i<residuals.length;i++)assert(equal(residuals[i],(i===3||i===5)?delta:zero),"tree residual "+i);
 assert(a.length===13&&a.every(w=>w[0]>=0n)&&b.every(w=>w[0]>=0n),"row cap/positive");
 return "L="+L+": 13 stages, all 8 tree conditions checked, max relative residual "+delta.join("/")+ ".";
}

function gapCertificate(){
 const div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
 const choose=(n,k)=>{let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
 // F(Y)+2 as a cubic in x=Y².
 const P=[q(73,108),q(917,9),q(-3220,3),q(2800)];
 function shift(poly,l,w){
   let out=Array(poly.length).fill(zero);
   for(let i=0;i<poly.length;i++)for(let j=0;j<=i;j++)
     out[j]=add(out[j],mul(poly[i],mul(q(choose(i,j)),mul(pow(l,i-j),pow(w,j)))));
   return out;
 }
 function bern(poly,l,r){
   let a=shift(poly,l,sub(r,l)),n=poly.length-1;
   return Array.from({length:n+1},(_,i)=>{
     let s=zero;for(let j=0;j<=i;j++)s=add(s,mul(a[j],q(choose(i,j),choose(n,j))));return s;
   });
 }
 assert(shift(P,q(1,4),one).every(v=>v[0]>0n),"F tail");
 for(const[l,r]of [[zero,q(1,8)],[q(1,8),q(3,16)],[q(3,16),q(1,4)]])
   assert(bern(P,l,r).every(v=>v[0]>0n),"F Bernstein");
 const N1=mul(q(2800,99),q(801,160000)),N2=mul(q(5600,33),mul(q(43,600),q(1,400))),
       N3=q(700,120000);
 const small=sub(sub(sub(sub(q(8,27),N1),N2),N3),q(1,10));
 const largeA=sub(sub(sub(one,q(3,400)),q(9*43,600)),q(1,3));
 const large=sub(q(2800,81),add(mul(q(2800),q(801,160000)),mul(q(16800),mul(q(43,600),q(1,400)))));
 assert(small[0]>0n&&largeA[0]>0n&&large[0]>0n&&sub(sub(q(8,27),N3),q(1,10))[0]>0n,"good component");
 const integ=n=>div(sub(pow(q(3,2),n+1),pow(q(1,2),n+1)),q(n+1));
 const C=[[6,q(2800)],[4,q(3220,3)],[2,q(917,9)]].reduce((s,[n,c])=>add(s,mul(c,integ(n))),zero);
 const B=mul(q(8*400*400),add(q(1,4),q(1,9)));
 const gap=div(q(1,10),add(mul(q(21,10),B),mul(q(4),C)));
 assert(equal(C,q(925025,108))&&equal(B,q(4160000,9))&&equal(gap,q(27,271330250)),"gap constants");
 return "k=2, p=8: exact F+2 positivity (3 intervals and tail), both good-component bounds, mixture gap "+gap.join("/")+".";
}
const receipt=[...[1n,2n,4n,16n,256n].map(example),gapCertificate()].join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
