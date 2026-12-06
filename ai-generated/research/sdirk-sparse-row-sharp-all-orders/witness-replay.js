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
  row.push([i,1n]); A.push(row)
 }return A
}
function modrat(x,M){let P=BigInt(M),r=a=>(a%P+P)%P,[g,u,v]=egcd(x[1],P);assert(g===1n,'paid rational coefficient unit');return r(x[0]*u)}
let rows=[],cond=0,next=0,modct=0,largest=0,boundary=0;
for(let [k,p] of [[0,1],[0,2],[1,2],[1,3],[1,4],[1,5],[2,5],[2,6]]){
 let D=(k+1)**2,g=p===D+1?D:p,T=trees(p+1),U=T.filter(t=>t.ord<=g+1),N=U.length,Q=ff(p),scale=p===D+1?BigInt(p):1n;
 let target=U.map(t=>{
  let grade=t.ord-1,L=Q*scale**BigInt(grade);
  if(t.ord<=p){assert(L%t.gamma===0n);return L/t.gamma}
  if(p===D){let F=t.gamma/BigInt(t.ord);assert(F>0n&&L%F===0n);return L/F}
  return 0n;
 });
 let L=lattice(N),samples=[],G=[],W=null;
 for(let tick=0;tick<600&&!W;tick++){
  let A=graph(k,Math.max(3,2*g+2)),V=profiles(A,T),gi=G.length;G.push({A,V});
  for(let i=0;i<A.length;i++){let id=samples.length,v=U.map((t,j)=>V[j][i]);samples.push({gi,i,v});L.append(v,id)}
  W=L.solve(target,p)
 }
 assert(!!W,'fixed-diagonal witness search not finished '+k+' '+p);
 let weights=new Map();for(let [id,c] of W){let b=div(c,rat(Q));assert(allowed(b[1],p),'forbidden denominator');weights.set(id,b)}
 let val=T.map(()=>Z),used=new Set();
 for(let [id,b] of weights){let a=samples[id],X=G[a.gi];used.add(a.gi);for(let i=0;i<T.length;i++)val[i]=add(val[i],mul(b,rat(X.V[i][a.i],scale**BigInt(T[i].ord-1))))}
 let bad=0;
 for(let i=0;i<T.length;i++){
  let t=T[i],v=mul(rat(t.gamma),val[i]);
  if(t.ord<=p){assert(eq(v,rat(1)),'fixed-diagonal exact order');cond++}
  else if(!eq(v,rat(1)))bad++;
 }
 assert(bad>0,'next grade fails');next+=bad;
 let bush=T.findIndex(t=>t.ord===p+1&&t.ch.length===p&&t.ch.every(i=>i===0));
 if(p<D)assert(eq(val[bush],Z),'prescribed zero bush');
 if(p===D)assert(eq(val[bush],rat(1)),'boundary bush equals gamma=1');
 if(p>=D){let m1=T.findIndex(t=>t.ord===D&&t.ch.length===D-1&&t.ch.every(i=>i===0)),m2=T.findIndex(t=>t.ord===D+1&&t.ch.length===D&&t.ch.every(i=>i===0));
  assert(eq(val[m2],mul(rat(BigInt(D),scale),val[m1])),'boundary relation');boundary++}
 let primes=[2,3,5,7,11,13,17].filter(x=>x>p),M=primes[0];
 for(let mod of [M,M*M,M*primes[1]]){
  let P=BigInt(mod),R=val.map((_,i)=>{let z=0n;for(let [id,b] of weights){let a=samples[id];z=(z+modrat(b,mod)*modrat(rat(G[a.gi].V[i][a.i],scale**BigInt(T[i].ord-1)),mod))%P}return (z+P)%P});
  let nbad=0;for(let i=0;i<T.length;i++){let a=T[i].gamma*R[i]%P;if(T[i].ord<=p){assert(a===1n,'fixed-diagonal paid-ring order');modct++}else if(a!==1n)nbad++}
  assert(nbad>0,'exact specialization')
 }
 let s=0;for(let gi of used){let A=G[gi].A;s+=A.length;assert(A.every((r,i)=>r.length<=k+1&&r.some(([j,z])=>j===i&&z===1n)&&r.every(([j])=>j<=i)),'strict SDIRK support')}
 let size=Math.max(...[...weights.values()].map(r=>r.map(x=>String(x<0n?-x:x).length).reduce((a,b)=>Math.max(a,b),0)));
 largest=Math.max(largest,size);
 rows.push([k,p,'1/'+String(scale),g,N,L.size(),G.length,used.size,s,weights.size,bad,size,M]);
}
text('Strict SDIRK universal witnesses: '+rows.length+' exact tableaux, '+cond+' exact order conditions, '+next+' failing next-grade conditions, '+modct+' paid-ring specialization reads; '+boundary+' exact boundary moment relations. Largest coefficient digit count '+largest+'.');
text('Rows [offdiag k,order,common diagonal,grade budget,tree coords,lattice rank,graphs tried,used blocks,stages,nonzero weights,next failures,max digits,first unpaid prime]: '+JSON.stringify(rows)+'.');
