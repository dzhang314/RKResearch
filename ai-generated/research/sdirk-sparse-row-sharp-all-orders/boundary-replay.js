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
function rank(cols,O){
 let B=[];
 for(let v of cols){
  v=new Map(v);for(let [k,w] of B){let c=v.get(k);if(c)addscaled(v,w,-c,O)}
  if(!v.size)continue;
  let pivot=[...v].find(([k,x])=>O.unit(x));assert(pivot,'nonzero torsion residue');
  let [k,x]=pivot,z=O.inv(x);for(let [q,a] of v)v.set(q,O.mod(a*z));B.push([k,v])
 }return B.length
}
function determinantMoments(k){
 let n=k+1,det=new Map();
 function rec(r,u,par,I){
  if(r===n){let key=I.slice().sort((a,b)=>a-b).join(','),z=(det.get(key)||0)+par;if(z)det.set(key,z);else det.delete(key);return}
  for(let j=0;j<u.length;j++)rec(r+1,u.filter((_,i)=>i!==j),par*(j%2?-1:1),[...I,r+u[j]])
 }rec(0,Array.from({length:n},(_,i)=>i),1,[]);
 return det;
}
function vandermondeOrbit(n,O){
 // Direct expansion in labeled Y-variables, then collect permutation-orbit sums.
 let F=new Map([[Array(n).fill(0).join(','),1]]);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
  let G=new Map();
  for(let [K,c] of F)for(let a=0;a<=2;a++){
   let V=K.split(',').map(Number);V[i]+=a;V[j]+=2-a;let S=V.join(','),v=O.mod((G.get(S)||0)+c*(a===1?-2:1));if(v)G.set(S,v);else G.delete(S);
  }F=G
 }
 let G=new Map();for(let [K,c] of F){let S=K.split(',').map(x=>Number(x)+128).sort((a,b)=>a-b).join(','),v=O.mod((G.get(S)||0)+c);if(v)G.set(S,v);else G.delete(S)}return G;
}
let ranks=0,cols=0,kernels=0,polys=0;
for(let k=1;k<=4;k++){
 let D=(k+1)**2,p=[7,11,17,29,37].find(x=>x>D),det=determinantMoments(k);
 for(let r=1;r<=D;r++){
  let d=D-r;if(k===4&&r>5&&d>4)continue;
  let mon=parts(r,d);if(!mon.length)continue;
  for(let M of [p,p*p]){
   let O=modops(M),V=mon.map(I=>image(I,k,M)),z=rank(V,O),expected=r===k+1?1:0;
   assert(z===mon.length-expected,'exact boundary kernel dimension');ranks++;cols+=V.length;kernels+=expected;
  }
 }
 for(let M of [p,p*p]){
  let O=modops(M),F=new Map(),G=new Map();
  for(let [I,c] of det){let J=I.split(',').map(Number);addscaled(F,image(J,k,M),c,O);addscaled(G,image(J,k+1,M),c,O)}
  assert(F.size===0,'k-atom kernel');let H=vandermondeOrbit(k+1,O);
  assert(G.size===H.size&&[...G].every(([I,c])=>H.get(I)===c),'boundary extraction squared Vandermonde');polys++;
 }
}
text('Boundary moment kernel: '+ranks+' exact field/prime-square bidegree ranks, '+cols+' columns tested, '+kernels+' one-dimensional kernel blocks, '+polys+' squared-Vandermonde extraction checks (k=1..4; selected k4).');

function detZ(A){
 A=A.map(r=>r.slice());let n=A.length,sg=1n,q=1n;if(!n)return 1n;
 for(let k=0;k<n-1;k++){let i=k;while(i<n&&!A[i][k])i++;if(i===n)return 0n;if(i!==k){[A[i],A[k]]=[A[k],A[i]];sg=-sg}
  let v=A[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){let t=v*A[i][j]-A[i][k]*A[k][j];assert(t%q===0n,'Bareiss');A[i][j]=t/q}A[i][k]=0n}q=v;
 }return sg*A[n-1][n-1]
}
let alpha=0,alphaRows=0,dp=0;
for(let n=1;n<=32;n++){
 let D=n*n,L=fac(2*n),v=Array.from({length:n},(_,j)=>(-1n)**BigInt(n+1+j)*fac(j+n)/(fac(j)**2n*fac(n-1-j)));
 assert(v.reduce((a,b)=>a+b,0n)===BigInt(D),'endpoint alpha');
 for(let i=0;i<n;i++){let z=v.reduce((a,b,j)=>a+b*(L/BigInt(i+j+1)),0n);assert(z===L,'Hilbert inverse row');alphaRows++}alpha++;
 if(n<=12){
  let H=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>L/BigInt(i+j+1))),d=detZ(H);
  assert(d!==0n);
  for(let x of [-2n,-1n,0n,1n,2n,4n])for(let gamma of [-2n,0n,1n,3n]){
   let B=H.map(r=>r.map(h=>x*h-gamma*L)),b=detZ(B);
   assert(b===d*x**BigInt(n-1)*(x-BigInt(D)*gamma),'rank-one determinant reference');dp++;
  }
 }
}
text('Common-diagonal determinant: '+alpha+' exact endpoint-Hilbert identities, '+alphaRows+' rational moment rows, '+dp+' fraction-free affine determinant evaluations.');
