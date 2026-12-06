const text=console.log;
const assert=(v,m='assert')=>{if(!v)throw Error(m)};
const fact=[1n];function fac(n){while(fact.length<=n)fact.push(fact.at(-1)*BigInt(fact.length));return fact[n]}
const choose=(n,k)=>k<0||k>n?0n:fac(n)/(fac(k)*fac(n-k));
const gz=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a};
function modops(M){
 const mod=x=>{let r=x%M;return r<0?r+M:r};
 const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a};
 const inv=a=>{let t=0,u=1,b=M;a=mod(a);while(a){let q=Math.floor(b/a);[b,a]=[a,b-q*a];[t,u]=[u,t-q*u]}assert(b===1,'nonunit modular pivot');return mod(t)};
 return {M,mod,gcd,inv,unit:a=>gcd(a,M)===1};
}
function parts(r,d){
 let out=[];const rec=(r,d,min,a)=>{
  if(!r){if(!d)out.push(a.slice());return}
  for(let j=min;j*r<=d;j++){a.push(j);rec(r-1,d-j,j,a);a.pop()}
 };rec(r,d,0,[]);return out
}
// Store sums of coefficients over permutation orbits of the k atom slots.
// Since each orbit size divides k!, a unit in these tested rings, this does
// not change the kernel. Multiplication by one moment counts equal slots.
function image(I,k,M){
 const O=modops(M),BASE=128;
 let f=new Map([[Array(k).fill(0).join(','),1]]);
 for(let j of I){
  let q=new Map();
  for(let [key,c] of f){
   let v=key.split(',').map(Number);
   for(let i=0;i<k;){
    let z=i+1;while(z<k&&v[z]===v[i])z++;
    let w=v.slice();w[i]+=BASE+j;w.sort((a,b)=>a-b);
    let id=w.join(','),a=O.mod((q.get(id)||0)+c*(z-i));if(a)q.set(id,a);else q.delete(id);
    i=z;
   }
  }f=q;
 }return f
}
function addscaled(u,v,c,O){
 for(let [k,z] of v){let a=O.mod((u.get(k)||0)+c*z);if(a)u.set(k,a);else u.delete(k)}
}
function fullrank(cols,O){
 let B=[];
 for(let v of cols){
  v=new Map(v);for(let [k,w] of B){let c=v.get(k);if(c)addscaled(v,w,-c,O)}
  assert(v.size>0,'unexpected moment kernel');
  let pivot=[...v].find(([k,x])=>O.unit(x));assert(pivot,'torsion without a unit pivot');
  let [k,x]=pivot,z=O.inv(x);for(let [q,a] of v)v.set(q,O.mod(a*z));B.push([k,v])
 }return B.length
}
const primeList=[7,11,17,29,37,53];
let blocks=0,columns=0,largest=0,top=0;
for(let k=1;k<=4;k++){
 let D=(k+1)**2,P=primeList.find(x=>x>D);
 for(let r=0;r<D;r++)for(let d=0;r+d<D;d++){
  // Exhaust all bidegrees for k<=3; sample the k4 case at low
  // total weights and across sparse/high near-boundary bidegrees.
  if(k===4&&r+d>15&&r>5&&d>4)continue;
  let mon=parts(r,d);if(!mon.length)continue;largest=Math.max(largest,mon.length);
  for(let M of [P,P*P]){
   let C=mon.map(I=>image(I,k,M));assert(fullrank(C,modops(M))===mon.length,'moment injection');blocks++;columns+=C.length;
  }
 }
 let det=new Map(),n=k+1;
 function rec(r,u,par,I){
  if(r===n){
   let key=I.slice().sort((a,b)=>a-b).join(','),v=(det.get(key)||0)+par;if(v)det.set(key,v);else det.delete(key);return
  }
  for(let j=0;j<u.length;j++)rec(r+1,u.filter((_,i)=>i!==j),par*(j%2?-1:1),[...I,r+u[j]])
 }rec(0,Array.from({length:n},(_,i)=>i),1,[]);
 assert(det.get(Array.from({length:n},(_,i)=>2*i).join(','))===1,'nonzero top determinant');
 let O=modops(P*P),w=new Map();for(let [I,c] of det)addscaled(w,image(I.split(',').map(Number),k,O.M),c,O);
 assert(w.size===0,'first Hankel identity');top++;
}
text('Weighted moment map: '+blocks+' exact bidegree/ring rank tests, '+columns+' independent columns, largest block '+largest+'; first nonzero Hankel relations verified at all '+top+' ceilings (k=1..4, exhaustive k<=3, selected k4).');
