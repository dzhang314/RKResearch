"use strict";
const z=[0n,1n],o=[1n,1n],abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],aq=a=>[abs(a[0]),a[1]],assert=(s,m)=>{if(!s)throw Error(m)};
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),fmt=a=>a[0]+"/"+a[1],pow=(a,k)=>{let x=o;while(k--)x=mul(x,a);return x};
const cols=(A,F)=>A.map(row=>F.map(i=>row[i])),transpose=A=>A[0].map((_,i)=>A.map(row=>row[i]));
function trees(K){
 let t=[{n:1,cs:[],fac:1n,key:"()",chain:true,label:"leaf"}];
 for(let n=2;n<=K;n++){
  let upto=t.length,cs=[];
  function visit(rem,i){
   if(!rem){let fac=BigInt(n);for(let j of cs)fac*=t[j].fac;const key="("+cs.map(j=>t[j].key).join("")+")";t.push({n,cs:cs.slice(),fac,key,chain:cs.length===1&&t[cs[0]].chain});return;}
   for(let j=i;j<upto&&t[j].n<=rem;j++){cs.push(j);visit(rem-t[j].n,j);cs.pop();}
  }visit(n-1,0);
 }return t;
}
const D=(x,d=z)=>({x,d}),DA=(a,b)=>D(add(a.x,b.x),add(a.d,b.d)),DM=(a,b)=>D(mul(a.x,b.x),add(mul(a.d,b.x),mul(a.x,b.d)));
function gradient(A,b,ts){
 const s=b.length,vars=[];
 for(let i=0;i<s;i++)if(b[i][0])vars.push(["b",i]);
 for(let i=0;i<s;i++)for(let j=0;j<i;j++)if(A[i][j][0])vars.push(["a",i,j]);
 const J=ts.map(()=>[]);
 for(let v of vars){
  let B=b.map((x,i)=>D(x,v[0]==="b"&&v[1]===i?x:z)),AA=A.map((row,i)=>row.map((x,j)=>D(x,v[0]==="a"&&v[1]===i&&v[2]===j?x:z)));
  const phi=[];
  for(let t of ts){
   const p=Array(s).fill(D(o));
   for(let k of t.cs){
    for(let i=0;i<s;i++){let a=D(z);for(let j=0;j<i;j++)if(AA[i][j].x[0]||AA[i][j].d[0])a=DA(a,DM(AA[i][j],phi[k][j]));p[i]=DM(p[i],a);}
   }
   phi.push(p);let w=D(z);for(let i=0;i<s;i++)w=DA(w,DM(B[i],p[i]));J[phi.length-1].push(mul(Q(t.fac),w.d));
  }
 }
 return {J,vars};
}
function independent(C){
 let R=[],basis=[],piv=[];
 for(let raw of C){
  let row=raw.slice();
  for(let k=0;k<basis.length;k++){let a=row[piv[k]];if(a[0])row=row.map((x,i)=>sub(x,mul(a,basis[k][i])));}
  let j=row.findIndex(x=>x[0]);if(j<0)continue;
  let a=row[j];basis.push(row.map(x=>div(x,a)));piv.push(j);R.push(raw);
 }return R;
}
function inverse(A){
 let n=A.length,B=A.map((row,i)=>row.concat(Array.from({length:n},(_,j)=>i===j?o:z)));
 for(let i=0;i<n;i++){
  let j=i;while(j<n&&!B[j][i][0])j++;if(j===n)return null;
  [B[i],B[j]]=[B[j],B[i]];let a=B[i][i];B[i]=B[i].map(x=>div(x,a));
  for(let k=0;k<n;k++)if(k!==i){let a=B[k][i];if(a[0])B[k]=B[k].map((x,j)=>sub(x,mul(a,B[i][j])));}
 }return B.map(r=>r.slice(n));
}
function subset(n,k,cb){let v=[];function f(i){if(v.length===k){cb(v.slice());return;}for(let j=i;j<=n-(k-v.length);j++){v.push(j);f(j+1);v.pop();}}f(0);}
function solveLP(C0,G){
 const C=independent(C0),n=G[0].length,r=C.length,d=n-r,vals=G.map(()=>z),dualVals=G.map(()=>null),primal=G.map(()=>Array(n).fill(z)),dual=G.map(()=>[]);
 if(!r){return {rank:0,vals:G.map(g=>sum(g.map(aq))),vertices:1,primal:G.map(g=>g.map(a=>a[0]<0n?neg(o):o)),dual:G.map(()=>[])};}
 let vertices=0;
 subset(n,r,F=>{
  const inv=inverse(cols(C,F));if(!inv)return;
  const A=Array.from({length:n},(_,i)=>i).filter(i=>!F.includes(i));
  const H=inv.map(row=>A.map(j=>neg(dot(row,C.map(c=>c[j])))));
  // Each dual candidate matches the target on the chosen independent free columns.
  for(let k=0;k<G.length;k++){
   const g=G[k],lambda=transpose(inv).map(row=>dot(row,F.map(i=>g[i])));
   const residual=g.map((x,i)=>sub(x,dot(lambda,C.map(row=>row[i]))));
   const value=sum(residual.map(aq));
   if(dualVals[k]===null||lt(value,dualVals[k])){dualVals[k]=value;dual[k]=lambda;}
  }
  const signs=Array(d).fill(o);
  function loop(i){
   if(i<d){signs[i]=o;loop(i+1);signs[i]=neg(o);loop(i+1);return;}
   const u=H.map(row=>dot(row,signs));if(u.some(x=>lt(o,aq(x))))return;
   const delta=Array(n).fill(z);for(let j=0;j<r;j++)delta[F[j]]=u[j];for(let j=0;j<d;j++)delta[A[j]]=signs[j];vertices++;
   for(let k=0;k<G.length;k++){const value=dot(G[k],delta);if(lt(vals[k],value)){vals[k]=value;primal[k]=delta;}}
  }loop(0);
 });
 assert(vertices>0,"vertices");
 for(let k=0;k<G.length;k++){
  assert(dualVals[k]!==null&&eq(vals[k],dualVals[k]),"primal dual equality");
  assert(C.every(row=>eq(dot(row,primal[k]),z))&&primal[k].every(x=>!lt(o,aq(x))),"primal feasible");
  const h=G[k].map((x,i)=>sub(x,dot(dual[k],C.map(row=>row[i]))));
  assert(eq(sum(h.map(aq)),vals[k])&&eq(dot(G[k],primal[k]),vals[k]),"certificates");
 }
 return {rank:r,vals,vertices,primal,dual};
}
const method=(name,A,b,p)=>({name,A:A.map(row=>row.map(x=>Array.isArray(x)?Q(...x):Q(x))),b:b.map(x=>Array.isArray(x)?Q(...x):Q(x)),p});
const methods=[
 method("midpoint",[[0,0],[[1,2],0]],[0,1],2),
 method("Ralston2",[[0,0],[[2,3],0]],[[1,4],[3,4]],2),
 method("Heun2",[[0,0],[1,0]],[[1,2],[1,2]],2),
 method("Heun3",[[0,0,0],[[1,3],0,0],[0,[2,3],0]],[[1,4],0,[3,4]],3),
 method("SSPRK3",[[0,0,0],[1,0,0],[[1,4],[1,4],0]],[[1,6],[1,6],[2,3]],3),
 method("classicalRK4",[[0,0,0,0],[[1,2],0,0,0],[0,[1,2],0,0],[0,0,1,0]],[[1,6],[1,3],[1,3],[1,6]],4),
 method("3/8 rule",[[0,0,0,0],[[1,3],0,0,0],[[-1,3],1,0,0],[1,-1,1,0]],[[1,8],[3,8],[3,8],[1,8]],4)
];
const receipts=[],certs=[];
for(let m of methods){
 const ts=trees(m.p+1),{J,vars}=gradient(m.A,m.b,ts),C=J.filter((_,i)=>ts[i].chain&&ts[i].n<=m.b.length);
 const paid=ts.map((t,i)=>[t,i]).filter(([t])=>t.n<=m.p&&!t.chain),principal=ts.map((t,i)=>[t,i]).filter(([t])=>t.n===m.p+1&&!t.chain);
 const groups=[];
 if(paid.length)groups.push({kind:"paid, all chains fixed",C,targets:paid});
 for(let n=3;n<=m.p;n++){
  let tg=paid.filter(([t])=>t.n===n);if(tg.length&&n>3)groups.push({kind:"grade "+n+", chains+lower fixed",C:C.concat(J.filter((_,i)=>ts[i].n<n&&!ts[i].chain)),targets:tg});
 }
 if(principal.length)groups.push({kind:"principal, all paid fixed",C:C.concat(J.filter((_,i)=>ts[i].n<=m.p&&!ts[i].chain)),targets:principal});
 const rr={method:m.name,active:vars.length,allPaidMinima:ts.every((t,i)=>t.n>m.p||eq(sum(J[i].map(aq)),Q(t.n))),groups:[]};
 for(let gr of groups){
  let G=gr.targets.map(([_,i])=>J[i]),sol=solveLP(gr.C,G);
  rr.groups.push({kind:gr.kind,rank:sol.rank,vertices:sol.vertices,values:gr.targets.map(([t],i)=>[t.key,fmt(sol.vals[i])])});
  certs.push({method:m.name,kind:gr.kind,vars,C:independent(gr.C).map(row=>row.map(fmt)),targets:gr.targets.map(([t],i)=>({tree:t.key,gradient:G[i].map(fmt),value:fmt(sol.vals[i]),delta:sol.primal[i].map(fmt),dual:sol.dual[i].map(fmt)}))});
 }
 receipts.push(rr);
}
const expected=[["midpoint","0/1"],["Ralston2","1/3"],["Heun2","3/2"],["Heun3","1/3"],["SSPRK3","3/4"]];
for(let [name,value] of expected){let row=receipts.find(r=>r.method===name);assert(row.groups[0].values[0][1]===value,"closed form "+name);}
const receipt=JSON.stringify({receipts,certs});
if(typeof text==="function")text(receipt);else console.log(receipt);
