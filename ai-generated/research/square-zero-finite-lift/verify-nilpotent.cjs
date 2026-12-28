#!/usr/bin/env node
// Exact factorial-localized seed and Jacobian minor checks, orders one through five.
const print=console.log;
const data=[
 {name:"Euler", p:1, n:1, primes:[],
  A:[[]],
  b:[1],
  minors:[[0]]},
 {name:"Heun", p:2, n:2, primes:[2],
  A:[[], [1]],
  b:["1/2", "1/2"],
  minors:[[0, 1]]},
 {name:"Kutta3", p:3, n:3, primes:[2, 3],
  A:[[], ["1/2"], [-1, 2]],
  b:["1/6", "2/3", "1/6"],
  minors:[[0, 1, 2, 3]]},
 {name:"3/8", p:4, n:4, primes:[2, 3],
  A:[[], ["1/3"], ["-1/3", 1], [1, -1, 1]],
  b:["1/8", "3/8", "3/8", "1/8"],
  minors:[[0, 1, 2, 3, 4, 5, 6, 8]]},
 {name:"paidC5", p:5, n:6, primes:[2, 3, 5],
  A:[[], ["1/3"], ["1/8", "3/8"], ["1/2", "-3/2", "2"], ["11/54", "-1/18", "2/9", "-1/27"], ["25/128", "-15/64", "7/32", "-9/256", "27/256"]],
  b:["-1/30", "0", "22/15", "2/15", "-27/10", "32/15"],
  minors:[[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18]]}
];
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function f(a,b=1n){let d=gcd(a,b)*(b<0n?-1n:1n);return [a/d,b/d]}
const F=x=>{let [a,b="1"]=String(x).split("/");return f(BigInt(a),BigInt(b))}, str=([a,b])=>String(a)+(b===1n?"":"/"+b),add=([a,b],[c,d])=>f(a*d+b*c,b*d),mul=([a,b],[c,d])=>f(a*c,b*d),div=([a,b],[c,d])=>f(a*d,b*c),neg=([a,b])=>[-a,b],Z=F(0),U=F(1);
let by=[[],["()"]];let children=new Map([["()",[]]]);for(let k=2;k<=6;k++){let pool=by.slice(1).flat().sort(), z=[];function go(left,lo,cs){if(!left){let s="("+cs.join("")+")";z.push(s);children.set(s,cs);return}for(let i=lo;i<pool.length;i++){let q=pool[i].length/2;if(q<=left)go(left-q,i,[...cs,pool[i]])}}go(k-1,0,[]);by.push(z)}
for (const row of data) {
 let {name,p,n,A,b}=row;
 const vb=Array.from({length:n},(_,i)=>[n,i]), va=A.flatMap((r,i)=>r.map((_,j)=>[i,j])), vs=[...va,...vb], dim=vs.length;
 const flatten=(a,b)=>[...a.flat(),...b];
 const a0=flatten(A,b);
 let trees=by.slice(1,p+1).flat(), N=trees.length;
 const unit=[...Array(n)].map(()=>1n);
 function jet(cols,K,diag=true,extraTrees=[]) {
  let H=1n;for(let c of cols)for(let x of c){let [,d]=F(x);H=H*d/gcd(H,d)}
  const sc=x=>{let [a,b]=F(x);return a*(H/b)}, X=cols.map((c,k)=>{let d=c.map(sc),P=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j&&k===1&&diag?H:0n));va.forEach(([i,j],t)=>P[i][j]=d[t]);return [P,d.slice(va.length)]});
  function pm(a,b){let out=Array(K+1).fill(0n);for(let j=0;j<=K;j++)for(let h=0;h<=j;h++)out[j]+=a[h]*b[j-h];return out}
  let cache=new Map, one=[1n,...Array(K).fill(0n)];
  function stage(t){if(cache.has(t))return cache.get(t);let w=unit.map(()=>one);for(let c of children.get(t)){let v=stage(c);w=w.map((wi,i)=>{let a=Array(K+1).fill(0n);for(let k=0;k<=K;k++)for(let j=0;j<=k;j++)for(let h=0;h<n;h++)a[k]+=X[j][0][i][h]*v[h][k-j];return pm(wi,a)})}cache.set(t,w);return w}
  return [...trees,...extraTrees].map(t=>{let v=stage(t),a=Array(K+1).fill(0n);for(let k=0;k<=K;k++)for(let j=0;j<=k;j++)for(let h=0;h<n;h++)a[k]+=X[j][1][h]*v[h][k-j];return a.map(u=>f(u,H**BigInt(t.length/2)))});
 }
 if (N!==[0,1,2,4,8,17][p])throw Error("tree count");
 let L=vs.map((_,i)=>jet([a0,vs.map((_,j)=>+(i===j))],1,false).map(j=>j[1]));

 function det(ix){
  let M=trees.map((_,i)=>ix.map(j=>L[j][i])), d=U;
  for(let i=0;i<N;i++){let j=M.findIndex((r,k)=>k>=i&&r[i][0]);if(j<0)return Z;if(j!==i){[M[j],M[i]]=[M[i],M[j]];d=neg(d)}d=mul(d,M[i][i]);for(let j=i+1;j<N;j++){let q=div(M[j][i],M[i][i]);for(let k=i;k<N;k++)M[j][k]=add(M[j][k],neg(mul(q,M[i][k])))}}
  return d;
 }
 const primes=row.primes.map(BigInt);
 function strip(d){if(!d)return 0n;for(let q of primes)while(d%q===0n)d/=q;return d}
 if(a0.some(x=>strip(F(x)[1])!==1n))throw Error("unpaid seed");
 let ds=row.minors.map(det);if(ds.some(x=>strip(x[1])!==1n)||strip(ds.reduce((g,x)=>gcd(g,x[0]),0n))!==1n)throw Error("right inverse");
 const expected={Euler:["1"],Heun:["-1/2"],Kutta3:["1/108"],"3/8":["-1/35831808"],paidC5:["49/73466403840000000000","151/36733201920000000000"]};
 if(JSON.stringify(ds.map(str))!==JSON.stringify(expected[name]))throw Error("determinant mismatch");
 let nxt=by[p+1], val=jet([a0],0,true,nxt);
 function dens(t){return children.get(t).reduce((a,c)=>a*dens(c),BigInt(t.length/2));}
 if(trees.some((t,i)=>val[i][0][0]*dens(t)!==val[i][0][1]))throw Error("base order");
 let g=0n;for(let i=0;i<nxt.length;i++){let [a,b]=val[N+i][0],d=f(dens(nxt[i])*a-b,b);g=gcd(g,d[0]);}
 if(strip(g)!==1n)throw Error("next defects not universal");
 print({name,determinants:ds.map(str),nextOrderNumeratorGCD:String(g),primes:primes.map(String)});
}
