const text=console.log;
const assert=(v,m='assert')=>{if(!v)throw Error(m)};
const fac=[1n];function ff(n){while(fac.length<=n)fac.push(fac.at(-1)*BigInt(fac.length));return fac[n]}
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a}
function egcd(a,b){let sa=a<0n?-1n:1n,sb=b<0n?-1n:1n;a*=sa;b*=sb;let s=1n,t=0n,u=0n,v=1n;while(b){let q=a/b;[a,b]=[b,a-q*b];[s,u]=[u,s-q*u];[t,v]=[v,t-q*v]}return [a,s*sa,t*sb]}
const rat=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);assert(d!==0n);if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]};
const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>rat(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],Z=rat(0);
function allowed(d,p){let f=ff(p);for(;;){let g=gcd(d,f);if(g===1n)return d===1n;d/=g}}
const plus=(a,b,x,y)=>a.map((v,i)=>x*v+y*b[i]);
function mplus(a,b,x,y){let m=new Map();if(x)for(let [j,c] of a)if(x*c)m.set(j,x*c);if(y)for(let [j,c] of b){let z=(m.get(j)||0n)+y*c;if(z)m.set(j,z);else m.delete(j)}return m}
function lattice(N){
 let basis=Array(N).fill(null);
 const floor=(a,b)=>{let q=a/b;return a%b<0n?q-1n:q};
 function subtract(col,w,q){
  if(!q)return col;
  return {v:plus(col.v,w.v,1n,-q),c:mplus(col.c,w.c,1n,-q)}
 }
 function tail(col,i){
  for(let j=i+1;j<N;j++)if(basis[j])col=subtract(col,basis[j],floor(col.v[j],basis[j].v[j]));
  return col;
 }
 function above(i){
  for(let j=0;j<i;j++)if(basis[j]){
   let old=basis[j],q=floor(old.v[i],basis[i].v[i]);
   if(q)basis[j]=tail(subtract(old,basis[i],q),i);
  }
 }
 function append(v,id){
  let c=new Map([[id,1n]]);
  for(let i=0;i<N;i++){
   let b=v[i];if(!b)continue;
   if(!basis[i]){
    if(b<0n){v=v.map(x=>-x);c=mplus(c,new Map(),-1n,0n)}
    basis[i]=tail({v,c},i);above(i);return true
   }
   let {v:w,c:d}=basis[i],a=w[i];assert(a>0n);
   if(b%a===0n){let q=b/a;v=plus(v,w,1n,-q);c=mplus(c,d,1n,-q);continue}
   let [g,x,y]=egcd(a,b);assert(x*a+y*b===g&&g>0n);
   let W=plus(w,v,x,y),D=mplus(d,c,x,y);
   v=plus(w,v,-b/g,a/g);c=mplus(d,c,-b/g,a/g);
   basis[i]=tail({v:W,c:D},i);above(i);assert(basis[i].v[i]===g&&v[i]===0n);
  }return false
 }
 function solve(target,p){
  let w=target.map(x=>rat(x)),cs=new Map();
  for(let i=0;i<N;i++){
   let a=w[i];if(!a[0])continue;
   if(!basis[i])return null;
   let {v,c}=basis[i],x=div(a,rat(v[i]));if(!allowed(x[1],p))return null;
   for(let j=i;j<N;j++)if(v[j])w[j]=sub(w[j],mul(x,rat(v[j])));
   for(let [j,z] of c){let u=add(cs.get(j)||Z,mul(x,rat(z)));if(u[0])cs.set(j,u);else cs.delete(j)}
  }
  assert(w.every(x=>!x[0]),'triangular solve residual');return cs
 }
 return {append,solve,size:()=>basis.filter(Boolean).length}
}
function trees(max){
 let T=[{ord:1,ch:[],gamma:1n}];
 for(let n=2;n<=max;n++){let cap=T.length;
  const rec=(rem,i,ch,G)=>{if(!rem){T.push({ord:n,ch:ch.slice(),gamma:BigInt(n)*G});return}for(let j=i;j<cap&&T[j].ord<=rem;j++){ch.push(j);rec(rem-T[j].ord,j,ch,G*T[j].gamma);ch.pop()}};
  rec(n-1,0,[],1n)
 }return T
}
function profiles(A,T){
 let s=A.length,one=Array(s).fill(1n),V=[],AV=[];
 for(let t of T){let w=one.slice();for(let j of t.ch)w=w.map((x,i)=>x*AV[j][i]);V.push(w);AV.push(A.map(row=>row.reduce((a,[j,c])=>a+c*w[j],0n)))}
 return V
}
let seed=20261206;function rng(m){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed/4294967296*m)}
function graph(k,s){
 let A=[];
 for(let i=0;i<s;i++){
  let choices=Array.from({length:i},(_,j)=>j),row=[];
  for(let a=0;a<Math.min(k,i);a++){let j=choices.splice(rng(choices.length),1)[0],c=BigInt(rng(7)-3);if(c)row.push([j,c])}
  A.push(row)
 }return A
}
function modrat(x,M){let P=BigInt(M),r=a=>(a%P+P)%P,[g,u,v]=egcd(x[1],P);assert(g===1n,'paid rational coefficient unit');return r(x[0]*u)}
let rows=[],cond=0,next=0,modct=0,largest=0,density=0,denseCases=0;
for(let [k,p] of [[1,1],[1,2],[1,3],[1,4],[2,4],[2,5],[2,6],[3,6]]){
 let D=(k+1)**2,g=p===D?p-1:p,T=trees(p+1),U=T.filter(t=>t.ord<=g+1),N=U.length,Q=ff(p),target=U.map(t=>t.ord<=p?Q/t.gamma:0n);
 const L=lattice(N),samples=[],G=[];let W=null;
 for(let tick=0;tick<600&&!W;tick++){
  let A=graph(k,Math.max(3,2*g+2)),V=profiles(A,T),gi=G.length;G.push({A,V});
  for(let i=0;i<A.length;i++){
   let id=samples.length,v=U.map((t,j)=>V[j][i]);samples.push({gi,i,v});L.append(v,id);
  }
  W=L.solve(target,p);
 }
 assert(!!W,'integer grid witness search not finished '+k+' '+p);
 let weights=new Map();for(let [id,c] of W){let b=div(c,rat(Q));assert(allowed(b[1],p),'forbidden denominator');weights.set(id,b)}
 // Verify exact rooted-tree weights in the combined actual sparse blocks,
 // including every next-order condition, not merely the lattice residual.
 let val=T.map(()=>Z),used=new Set();
 for(let [id,b] of weights){let a=samples[id],X=G[a.gi];used.add(a.gi);for(let i=0;i<T.length;i++)val[i]=add(val[i],mul(b,rat(X.V[i][a.i])))}
 let bad=0;
 for(let i=0;i<T.length;i++){let t=T[i],r=mul(rat(t.gamma),val[i]);if(t.ord<=p){assert(eq(r,rat(1)),'universal exact order');cond++}else if(!eq(r,rat(1)))bad++}
 assert(bad>0,'exact next-order failure');next+=bad;
 let bush=T.findIndex(t=>t.ord===p+1&&t.ch.length===p&&t.ch.every(i=>i===0));
 if(p<D)assert(eq(val[bush],Z),'explicit top bush zero');
 let primes=[2,3,5,7,11,13,17].filter(x=>x>p),M=primes[0],M2=M*M;
 for(let mod of [M,M2,M*primes[1]]){
  let R=val.map((_,i)=>{let z=0n,P=BigInt(mod);for(let [id,b] of weights){let a=samples[id];z=(z+modrat(b,mod)*G[a.gi].V[i][a.i])%P}return (z+P)%P});
  let bad=0;for(let i=0;i<T.length;i++){let v=T[i].gamma*R[i]%BigInt(mod);if(T[i].ord<=p){assert(v===1n,'paid ring specialization');modct++}else bad+=v!==1n}assert(bad>0,'exact specialized order')
 }

 if(p>4){
  let Dreads=Array(p-4).fill(Z),clocks=new Set(),nonzero=new Set(),cache=new Map();
  for(let [id,b] of weights){
   let {gi,i}=samples[id],A=G[gi].A;
   if(!cache.has(gi)){
    let c=A.map(r=>r.reduce((a,[j,z])=>a+z,0n)),ac=A.map(r=>r.reduce((a,[j,z])=>a+z*c[j],0n)),ac2=A.map(r=>r.reduce((a,[j,z])=>a+z*c[j]*c[j],0n));
    cache.set(gi,{c,d:c.map((x,j)=>x*ac2[j]-ac[j]*ac[j])});
   }
   let {c,d}=cache.get(gi);
   if(d[i]!==0n){
    clocks.add(String(c[i]));if(c[i]!==0n)nonzero.add(String(c[i]));
    let agg=new Map();for(let [j,z] of A[i])agg.set(String(c[j]),(agg.get(String(c[j]))||0n)+z);
    assert([...agg.values()].filter(x=>x!==0n).length>=2,'dense predecessor clocks');
   }
   for(let j=0;j<p-4;j++)Dreads[j]=add(Dreads[j],mul(b,rat(d[i]*c[i]**BigInt(j))));
  }
  for(let j=0;j<Dreads.length;j++){assert(eq(Dreads[j],rat(1,12*(5+j))),'density moment');density++}
  assert(clocks.size>=Math.ceil((p-4)/2)&&nonzero.size>=Math.floor((p-4)/2),'dense output-clock lower');denseCases++;
 }
 let s=0;for(let gi of used){let A=G[gi].A;s+=A.length;assert(A.every((r,i)=>r.length<=k&&r.every(([j])=>j<i)),'row sparsity')}
 let size=Math.max(...[...weights.values()].map(r=>r.map(x=>String(x<0n?-x:x).length).reduce((a,b)=>Math.max(a,b),0)));
 largest=Math.max(largest,size);
 rows.push([k,p,g,N,L.size(),G.length,used.size,s,weights.size,bad,size,M]);
}
text('Universal paid-ring witnesses: '+rows.length+' exact sparse tableaux, '+cond+' exact order conditions, '+next+' failing next-grade conditions; '+modct+' order checks after prime/prime-square/composite specialization. Largest coefficient decimal digit count '+largest+'.');
text('Rows [row k,order,budget grade,tree coords,lattice rank,graphs tried,used blocks,stages,nonzero weights,next failures,max digits,first unpaid-prime modulus]: '+JSON.stringify(rows)+'.');
text('Dense-output consequences: '+denseCases+' sparse witness tableaux above order four, '+density+' exact shifted determinant readouts and support counts.');
