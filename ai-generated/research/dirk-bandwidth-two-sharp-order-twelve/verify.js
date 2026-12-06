const text=console.log;
const CERT=require('./reference-certificate.json');
const assert=(x,m='assert')=>{if(!x)throw Error(m)};
function trees(max){
 let T=[{ord:1,ch:[],gam:1n}];
 for(let n=2;n<=max;n++){let lim=T.length;
  const rec=(r,j,c,g)=>{if(!r){T.push({ord:n,ch:c.slice(),gam:BigInt(n)*g});return}for(let i=j;i<lim&&T[i].ord<=r;i++){c.push(i);rec(r-T[i].ord,i,c,g*T[i].gam);c.pop()}};
  rec(n-1,0,[],1n)
 }return T
}
function make(g){
 let T=trees(g+1),B=BigInt(g+1),power=[1n];for(let i=1;i<=6*g+3;i++)power.push(power.at(-1)*B);
 let cache=new Map(),extCache=new Map();
 const mul=(P,Q)=>{let R=new Map();for(let [a,b] of P)for(let [c,d] of Q)R.set(a+c,(R.get(a+c)||0)+b*d);return R};
 const sumInto=(P,Q)=>{for(let [a,b] of Q)P.set(a,(P.get(a)||0)+b)};
 function ex(i,n){
  let key=i+':'+n;if(extCache.has(key))return extCache.get(key);
  let P=poly(i,n),R=new Map();for(let h=1;h<=2;h++)for(let [a,b] of P){let t=a*power[3*h]+power[h];R.set(t,(R.get(t)||0)+b)}
  if(n>0)for(let [a,b] of poly(i,n-1))R.set(a+1n,(R.get(a+1n)||0)+b);
  // cache only extensions of shorter children
  if(T[i].ord<=g-2)extCache.set(key,R);return R
 }
 function poly(i,n){
  if(n<0||n>T[i].ord-1)return new Map();
  let key=i+':'+n;if(cache.has(key))return cache.get(key);
  let Q=Array.from({length:n+1},()=>new Map());Q[0].set(0n,1);
  for(let j of T[i].ch){let R=Array.from({length:n+1},()=>new Map()),E=Array.from({length:n+1},(_,a)=>ex(j,a));
   for(let a=0;a<=n;a++)for(let b=0;a+b<=n;b++)if(Q[a].size&&E[b].size)sumInto(R[a+b],mul(Q[a],E[b]));
   Q=R
  }
  if(T[i].ord<=g)cache.set(key,Q[n]);return Q[n]
 }
 return {T,poly,cache,extCache,B}
}
function paid(a,g){for(let p=2;p<=g;p++)while(a%p===0)a/=p;return a===1}
function batchPeel(P,U,g,levels,verbose){
 let remaining=U.slice(),piv=[];
 for(let pass=0;;pass++){
  let owner=new Map();
  for(let i of remaining){
   for(let n of levels)for(let [key,a] of P(i,n)){
    assert(a>0&&a<1000000&&Number.isSafeInteger((i+1)*1000000+a),"exact owner encoding");
    if(owner.has(key))owner.set(key,0);else owner.set(key,(i+1)*1000000+a);
   }
  }
  let found=new Map();for(let [key,v] of owner)if(v){
   let i=Math.floor(v/1000000)-1,a=v%1000000;
   if(paid(a,g)&&!found.has(i))found.set(i,[key,a]);
  }
  if(verbose)text(JSON.stringify({g,levels,pass,remaining:remaining.length,monomials:owner.size,peel:found.size}));
  if(!found.size)break;
  for(let [i,[key,a]] of found)piv.push([i,key,a]);
  remaining=remaining.filter(i=>!found.has(i));if(!remaining.length)break;
 }
 return {remaining,piv}
}

const mod=(x,M)=>(x%M+M)%M;
let seed=1202026;function rng(m){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed/4294967296*m)}
function diagDegree(x,B){let n=0,j=0;while(x){if(j%3===0)n+=Number(x%B);x/=B;j++}return n}
function directDual(T,g,X,M){
 let s=2*g+1,V=[],W=[],E=[],F=[],one=Array(s).fill(1),zero=Array(s).fill(0);
 for(let t of T){
  let v=one.slice(),w=zero.slice();
  for(let j of t.ch){
   for(let i=0;i<s;i++){let z=v[i];v[i]=mod(v[i]*E[j][i],M);w[i]=mod(w[i]*E[j][i]+z*F[j][i],M)}
  }
  V.push(v);W.push(w);
  let a=zero.slice(),b=zero.slice();
  for(let i=0;i<s;i++){
   let d=s-1-i;
   for(let h=1;h<=2&&h<=i;h++){a[i]=mod(a[i]+X[d][h]*v[i-h],M);b[i]=mod(b[i]+X[d][h]*w[i-h],M)}
   b[i]=mod(b[i]+X[d][0]*v[i],M)
  }
  E.push(a);F.push(b)
 }return {V,W}
}
let evalct=0,pivct=0,certct=0,summary=[];
for(let g of [9,10,11]){
 let {T,poly,B}=make(g),U=T.map((t,i)=>t.ord===g+1?i:-1).filter(i=>i>=0);
 assert(U.length==={9:719,10:1842,11:4766}[g],'tree count');
 let A=batchPeel(poly,U,g,[0],false),P=batchPeel(poly,A.remaining,g,[0,1],false),R=P.remaining,all=[...A.piv,...P.piv];
 assert(A.piv.length==={9:703,10:1754,11:4406}[g]&&P.piv.length==={9:16,10:88,11:306}[g],'exact peel census');
 for(let [i,key,z] of all){let n=diagDegree(key,B);assert(n<=1&&poly(i,n).get(key)===z&&paid(z,g),'paid exact pivot');pivct++}
 assert(new Set(all.map(r=>r[0])).size===all.length&&R.length+all.length===U.length,'all recovered distinct');
 summary.push([g,U.length,A.piv.length,P.piv.length,R.length,[...new Set(all.map(x=>x[2]))].sort((a,b)=>a-b)]);
 if(g===11){
  assert(R.length===54&&CERT.scale==='51840'&&CERT.terms.length===53,'residual certificate size');
  let C=CERT.terms.map(([key,z])=>[BigInt(key),BigInt(z)]),Q=BigInt(CERT.scale);assert(39916800n%Q===0n,'paid common scale');
  assert(new Set(C.map(x=>x[0])).size===C.length,'certificate keys distinct');
  let layers=C.map(([k])=>diagDegree(k,B));assert(layers.every(x=>x<=1),'certificate paid layers');
  for(let i of R){
   let t=T[i],F=t.gam/BigInt(t.ord);assert(Q%F===0n,'forest factorial divisor');
   let z=C.reduce((a,[key,l],j)=>a+l*BigInt(poly(i,layers[j]).get(key)||0),0n);
   assert(z===Q/F,'exact integer reference-row certificate');certct++;
  }
 }
 // Independently evaluate the constant and first diagonal-degree layers
 // by dual-number recursion on actual banded matrices.
 for(let M of [101,169]){
  let X=Array.from({length:2*g+1},()=>Array.from({length:3},()=>rng(7)-3)),D=directDual(T,g,X,M),memo=new Map([[0n,1]]);
  function value(x){
   if(memo.has(x))return memo.get(x);
   let key=x,j=0,v=1;
   while(x){let z=Number(x%B);if(z){let q=X[Math.floor(j/3)]?.[j%3];assert(q!==undefined,'valid chronological variable');for(let l=0;l<z;l++)v=mod(v*q,M)}x/=B;j++}
   memo.set(key,v);return v
  }
  let samples=new Set([...R,U[0],U.at(-1)]);for(let i=0;i<24;i++)samples.add(U[rng(U.length)]);
  for(let i=0;i<12;i++)samples.add(rng(T.length));
  for(let i of samples)for(let n=0;n<=1;n++){
   let z=0;for(let [key,x] of poly(i,n))z=mod(z+x*value(key),M);
   assert(z===(n?D.W[i].at(-1):D.V[i].at(-1)),'independent dual stage recursion');evalct++;
  }
 }
}
text('Variable-diagonal bandwidth-two exact coefficient recovery: '+pivct+' unit singleton pivots, rows [grade,trees,pure,additional,remaining,unit factors] '+JSON.stringify(summary)+'.');
text('Residual grade11: '+certct+' exact integer equalities expressing (51840/forest factorial) by 53 actual monomial rows of diagonal degree at most1, denominator 1.');
text('Independent dual-number chronological controls: '+evalct+' exact evaluations of constant/first-diagonal tree polynomial layers on field and prime-square rings.');
