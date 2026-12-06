const text=console.log;
const assert=(v,m='assert')=>{if(!v)throw Error(m)};
function treeList(max){
 let T=[{ord:1,ch:[],gam:1n}];
 for(let n=2;n<=max;n++){let lim=T.length;
  const rec=(r,j,c,g)=>{if(!r){T.push({ord:n,ch:c.slice(),gam:BigInt(n)*g});return}for(let i=j;i<lim&&T[i].ord<=r;i++){c.push(i);rec(r-T[i].ord,i,c,g*T[i].gam);c.pop()}};
  rec(n-1,0,[],1n)
 }return T
}
function polys(k,gmax,T,gamma=0){
 let B=BigInt(gmax+1),pow=[1n];for(let i=1;i<=k*k*gmax+k;i++)pow.push(pow.at(-1)*B);
 let V=[],Ex=[];
 for(let t of T){
  if(t.ord>gmax+1)break;let w=new Map([[0n,1]]);
  for(let j of t.ch){let q=new Map();for(let [a,b] of w)for(let [c,d] of Ex[j])q.set(a+c,(q.get(a+c)||0)+b*d);w=q}
  V.push(w);let q=new Map(); if(gamma)for(let [a,b] of w)q.set(a,gamma*b);
  for(let d=1;d<=k;d++){let s=pow[k*d],r=pow[d-1];for(let [a,b] of w){let x=a*s+r;q.set(x,(q.get(x)||0)+b)}}
  Ex.push(q)
 }return V
}

const T=treeList(10),by=new Map(T.map((t,i)=>[t.ch.join(','),i]));
const sumTree=(a,b)=>by.get([...T[a].ch,...T[b].ch].sort((x,y)=>x-y).join(','));
const ext=t=>by.get(String(t));
const atGrade=g=>T.map((t,i)=>t.ord===g+1?i:-1).filter(i=>i>=0);
function peel(V,U,paid){
 let R=new Map(),C=new Map();
 for(let i of U){let L=[];for(let [key,a] of V[i]){
  if(!R.has(key))R.set(key,new Map());let row=R.get(key);row.set(i,a);L.push([key,row])
 }C.set(i,L)}
 let q=[...R.entries()].filter(([k,r])=>r.size===1),done=new Set(),piv=[];
 for(let h=0;h<q.length;h++){
  let [key,row]=q[h];if(row.size!==1)continue;let [i,a]=row.entries().next().value;if(done.has(i))continue;
  let u=Math.abs(a);for(let p=2;p<=paid;p++)while(u%p===0)u/=p;if(u!==1)continue;
  done.add(i);piv.push([i,key,a]);
  for(let [k,r] of C.get(i)){r.delete(i);if(r.size===1)q.push([k,r])}
 }
 let left=U.filter(i=>!done.has(i)),order=[...piv.map(z=>z[0]),...left];
 // Verify the selected minor's triangular zeros from the original
 // polynomials, independently of the mutation of the row dictionaries.
 for(let j=0;j<piv.length;j++){
  let [i,key,a]=piv[j];assert(V[i].get(key)===a,'pivot');
  for(let l=j+1;l<order.length;l++)assert(!V[order[l]].has(key),'triangular check');
 }
 return {piv,left,rows:R}
}
let V=polys(2,9,T),count=[1,1,2,4,9,20,48,115,286,719],pivots=0,full=[];
for(let g=0;g<=8;g++){
 let U=atGrade(g);assert(U.length===count[g],'tree enumeration');
 let P=peel(V,U,g);assert(!P.left.length,'full grade unit minor');pivots+=P.piv.length;
 full.push([g,U.length,[...new Set(P.piv.map(z=>z[2]))].sort((a,b)=>a-b)]);
}
text('Bandwidth-two full graded unit minors: '+pivots+' selected columns through grade8, rows [grade,trees,pivot factors] '+JSON.stringify(full)+'.');
const c=ext(0),c2=sumTree(c,c),ac=ext(c);
function detTrees(L,R){
 let out=new Map(),free=null;
 function rec(i,u,sg,root,perm){
  if(i===3){let v=(out.get(root)||0)+sg;if(v)out.set(root,v);else out.delete(root);if(perm.every((x,i)=>x===2-i))free=root;return}
  for(let j=0;j<u.length;j++)rec(i+1,u.filter((_,r)=>r!==j),sg*(j%2?-1:1),sumTree(root,ext(sumTree(L[i],R[u[j]]))),[...perm,u[j]])
 }rec(0,[0,1,2],1,0,[]);return{out,free}
}
const D=[detTrees([0,c,c2],[0,c,c2]),detTrees([0,c,c2],[0,c,ac]),detTrees([0,c,ac],[0,c,ac])],U=atGrade(9),F=D.map(x=>x.free);
assert(U.length===count[9]);
for(let i=0;i<3;i++)for(let j=0;j<3;j++)assert((D[i].out.get(F[j])||0)===(i===j?-1:0),'free determinant coords');
for(let d of D){
 let Z=new Map();for(let [i,a] of d.out)for(let [key,b] of V[i]){let x=(Z.get(key)||0)+a*b;if(x)Z.set(key,x);else Z.delete(key)}
 assert(!Z.size,'exact determinant identity');
}
let P=peel(V,U.filter(i=>!F.includes(i)),9);
assert(P.piv.length===712&&P.left.length===4,'boundary peel');
let wanted=[[1,1,1,1],[1,1,0,0],[0,0,2,1],[1,0,0,1]];
for(let r of wanted){
 let k=[...P.rows.entries()].find(([key,row])=>P.left.every((i,j)=>(row.get(i)||0)===r[j]))?.[0];
 assert(k!==undefined,'four by four row present');
 // Check from the original polynomial columns again.
 assert(P.left.every((i,j)=>(V[i].get(k)||0)===r[j]),'row exact')
}
function det(A){if(!A.length)return 1;return A[0].reduce((s,x,j)=>s+(-1)**j*x*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))),0)}
assert(det(wanted)===-1,'four by four unimodular minor');
text('Grade-nine boundary: '+U.length+' trees, three exact determinant identities; free coordinates '+JSON.stringify(F.map(i=>U.indexOf(i)))+' with diagonal −1; '+P.piv.length+' unit singleton pivots, factors '+JSON.stringify([...new Set(P.piv.map(z=>z[2]))].sort((a,b)=>a-b))+'; final coordinates '+JSON.stringify(P.left.map(i=>U.indexOf(i)))+', unit minor determinant '+det(wanted)+'.');

let seed=902026;function rng(m){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return Math.floor(seed/4294967296*m)}
const mod=(x,M)=>(x%M+M)%M;
function evaluated(A,T,M,max){
 let s=A.length,V=[],Av=[],one=Array(s).fill(1);
 for(let t of T){
  if(t.ord>max)break;let w=one.slice();for(let j of t.ch)w=w.map((a,i)=>mod(a*Av[j][i],M));V.push(w);
  Av.push(A.map(r=>r.reduce((a,[j,z])=>mod(a+z*w[j],M),0)));
 }return V
}
function keyDegree(x,B){let d=0;while(x){d+=Number(x%B);x/=B}return d}
let topct=0,evalct=0,detct=0;
for(let [k,g,gamma] of [[1,4,0],[2,9,0],[2,6,2],[2,6,-1]]){
 let W=polys(k,g,T,gamma),E=polys(k,g,T,0),B=BigInt(g+1);
 if(gamma)for(let i=0;i<W.length;i++){
  let f=new Map([...W[i]].filter(([key])=>keyDegree(key,B)===T[i].ord-1));
  assert(f.size===E[i].size&&[...f].every(([key,x])=>E[i].get(key)===x),'fixed-diagonal top homogeneous term');topct++;
 }
 for(let M of [101,121]){
  let s=k*g+1,X=Array.from({length:s},()=>Array.from({length:k},()=>rng(7)-3)),A=[];
  for(let i=0;i<s;i++){let r=[];for(let h=1;h<=k&&h<=i;h++){let z=X[s-1-i][h-1];if(z)r.push([i-h,z])}if(gamma)r.push([i,gamma]);A.push(r)}
  let v=evaluated(A,T,M,g+1),memo=new Map([[0n,1]]);
  const me=x=>{if(memo.has(x))return memo.get(x);let y=x,j=0,z=1;while(y){let a=Number(y%B);if(a){let w=X[Math.floor(j/k)]?.[j%k];assert(w!==undefined,'valid band variable');for(let l=0;l<a;l++)z=mod(z*w,M)}y/=B;j++}memo.set(x,z);return z};
  for(let i=0;i<W.length;i++){
   let val=0;for(let [key,z] of W[i])val=mod(val+z*me(key),M);
   assert(val===v[i].at(-1),'direct chronological recursion');evalct++;
  }
  if(k===2){
   let one=Array(s).fill(1),clock=A.map(r=>mod(r.reduce((a,[j,z])=>a+z,0),M)),aClock=A.map(r=>mod(r.reduce((a,[j,z])=>a+z*clock[j],0),M)),clock2=clock.map(x=>mod(x*x,M)),lists=[[one,clock,clock2],[one,clock,aClock]];
   for(let i=0;i<s;i++)for(let [e,f] of [[0,0],[0,1],[1,1]]){
    let H=Array.from({length:3},(_,r)=>Array.from({length:3},(_,t)=>mod(A[i].filter(([j])=>j<i).reduce((a,[j,z])=>a+z*lists[e][r][j]*lists[f][t][j],0),M)));
    assert(mod(det(H),M)===0,'actual offdiag determinant');detct++;
   }
  }
 }
}
text('Chronological polynomial controls: '+evalct+' direct last-stage tree evaluations, '+topct+' exact fixed-diagonal leading-polynomial identities, '+detct+' actual offdiagonal determinant checks.');

function unroll(A,b){
 let B=[],w=[],origin=[];
 function copy(i){
  let r=[];
  for(let [j,x] of A[i])if(j<i&&x!==0)r.push([copy(j),x]);
  let v=B.length,diag=A[i].find(([j])=>j===i)?.[1]||0;if(diag)r.push([v,diag]);
  B.push(r);w.push(0);origin.push(i);return v;
 }
 for(let i=0;i<b.length;i++)if(b[i])w[copy(i)]=b[i];
 return {A:B,b:w,origin};
}
let uc=0,profilect=0,outputct=0,pathct=0;
for(let type=0;type<3;type++)for(let k of [1,2,3])for(let rep=0;rep<14;rep++){
 let s=6,A=[],b=Array.from({length:s},()=>rng(7)-3),M=101;if(!b.some(Boolean))b[0]=1;
 for(let i=0;i<s;i++){
  let choices=Array.from({length:i},(_,j)=>j),r=[];
  for(let h=0;h<Math.min(k,i);h++){let j=choices.splice(rng(choices.length),1)[0],x=rng(7)-3;if(x)r.push([j,x])}
  let diag=type===0?0:type===1?2:rng(7)-3;if(diag)r.push([i,diag]);A.push(r);
 }
 let W=unroll(A,b),v=evaluated(A,T,M,6),u=evaluated(W.A,T,M,6),N=W.A.length,uses=Array(N).fill(0);
 for(let i=0;i<N;i++){
  let orig=W.origin[i],row=W.A[i].filter(([j])=>j<i);
  assert(row.length===A[orig].filter(([j])=>j<orig).length,'preserved row support');
  for(let [j,x] of row){uses[j]++;if(k===1)assert(i-j===1,'path width one')}
  if(type===1)assert(W.A[i].some(([j,z])=>j===i&&z===2),'common diagonal preserved');
  for(let t=0;t<u.length;t++){assert(u[t][i]===v[t][orig],'copied stage profile');profilect++}
 }
 assert(uses.every((x,i)=>x+(W.b[i]?1:0)<=1),'strict successor plus output use at most one');
 for(let t=0;t<u.length;t++){
  let a=mod(b.reduce((a,x,i)=>a+x*v[t][i],0),M),c=mod(W.b.reduce((a,x,i)=>a+x*u[t][i],0),M);assert(a===c,'entire series finite replay');outputct++;
 }
 uc++;if(k===1)pathct++;
}
text('Column/path unrolling controls: '+uc+' explicit/common/variable-diagonal tableaux, '+profilect+' copied-stage tree-vector checks, '+outputct+' exact elementary weights, '+pathct+' width-one path cases.');
