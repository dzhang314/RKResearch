// Exact modulo-four replay of rational split-node moment obstruction.
(function(emit){
"use strict";
const check=(x,m)=>{if(!x)throw Error(m)};
const gcd=(a,b)=>b?gcd(b,a%b):a;
const factors=[[0,1],[2,1],[1,1],[3,1],[1,0],[1,2]];
function mult(a,b){
 const c=Array(a.length+1).fill(0);
 for(let i=0;i<a.length;i++){c[i]=(c[i]+a[i]*b[0])%4;c[i+1]=(c[i+1]+a[i]*b[1])%4}
 return c
}
function binom(n,k){let a=1;for(let j=1;j<=k;j++)a=a*(n-j+1)/j;return a}
function test(h,k) {
 const d=k+h-1;
 let L=1n;for(let j=1;j<=d+1;j++)L=L/gcd(L,BigInt(j))*BigInt(j);
 const C=Array.from({length:h},(_,r)=>Array.from({length:k+1},(_,j)=>Number((L/BigInt(j+r+1))%4n)));
 // Independently check denominator clearing yields the claimed block equations.
 for(let r=0;r<h;r++){
   const j=h-1-r;
   const u=Number((L/BigInt(2*h))%4n);
   check(u%2===1,"central coefficient unit");
   for(let i=0;i<=k;i++)check((u*C[r][i])%4===(i===h+j?1:(i===j||i===2*h+j)?2:0),"block matrix");
 }
 let count=0,ok=0,blockOk=0;
 function go(left,start,p){
   if(!left){
     count++;
     const yes=C.every(row=>row.reduce((s,x,i)=>(s+x*p[i])%4,0)===0);
     const block=Array.from({length:h},(_,j)=>j).every(j=>(p[h+j]||0)===(2*((p[j]||0)+(p[2*h+j]||0)))%4);
     check(yes===block,"equivalent block test");
     if(yes)ok++;if(block)blockOk++;
     return;
   }
   for(let i=start;i<factors.length;i++)go(left-1,i,mult(p,factors[i]));
 }
 go(k,0,[1]);
 check(count===binom(k+5,5),"multiset count");
 check(ok===0&&blockOk===0,"obstruction failed");
 return {k,d,count};
}
for(const h of [2,4,8]){
 const out=[];for(let k=h;k<3*h;k++)out.push(test(h,k));
 emit({h,kMin:h,kMax:3*h-1,checked:out.reduce((a,r)=>a+r.count,0),solutions:0});
}
const bound=k=>{let h=2;while(k>=3*h)h*=2;check(h<=k&&k<3*h,"power-of-two choice");return 2*(k+h)};
emit({rationalPositiveOutputERKUpper:Array.from({length:19},(_,i)=>[i+2,bound(i+2)]),sharpFour:12,sharpFive:14});
})(typeof text==="function"?text:x=>console.log(JSON.stringify(x)));
