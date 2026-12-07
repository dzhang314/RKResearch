"use strict";
const z=[0n,1n],o=[1n,1n],abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}const g=gcd(n,d);return [n/g,d/g];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]);
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],lt=(a,b)=>a[0]*b[1]<b[0]*a[1],aq=a=>[abs(a[0]),a[1]],assert=(s,m)=>{if(!s)throw Error(m)};
const sum=a=>a.reduce(add,z),dot=(a,b)=>sum(a.map((x,i)=>mul(x,b[i]))),fmt=a=>a[0]+"/"+a[1],pow=(a,k)=>{let x=o;while(k--)x=mul(x,a);return x};

function trees(K){
 let t=[{n:1,cs:[],fac:1n}];
 for(let n=2;n<=K;n++){
  let upto=t.length,cs=[];
  function visit(rem,i){if(!rem){let fac=BigInt(n);for(let j of cs)fac*=t[j].fac;t.push({n,cs:cs.slice(),fac});return;}
   for(let j=i;j<upto&&t[j].n<=rem;j++){cs.push(j);visit(rem-t[j].n,j);cs.pop();}}
  visit(n-1,0);
 }return t;
}
const method=(name,A,b,p)=>({name,p,A:A.map(row=>row.map(x=>Array.isArray(x)?Q(...x):Q(x))),b:b.map(x=>Array.isArray(x)?Q(...x):Q(x))});
function fact(n){let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f;}
function extrap(p){
 let A=[],b=[],st=0;
 for(let k=1;k<=p;k++){
  const l=Q(((p-k)%2?-1n:1n)*BigInt(k)**BigInt(p-1),fact(k-1)*fact(p-k));
  for(let i=0;i<k;i++){const row=Array(st+i+1).fill(z);for(let j=0;j<i;j++)row[st+j]=Q(1,k);A.push(row);b.push(mul(l,Q(1,k)));}
  st+=k;
 }
 A=A.map(row=>row.concat(Array(st-row.length).fill(z)));return {name:"Euler extrapolation "+p,A,b,p};
}
const rk4=method("classical RK4",[[0,0,0,0],[[1,2],0,0,0],[0,[1,2],0,0],[0,0,1,0]],[[1,6],[1,3],[1,3],[1,6]],4);
const r38=method("three-eighths",[[0,0,0,0],[[1,3],0,0,0],[[-1,3],1,0,0],[1,-1,1,0]],[[1,8],[3,8],[3,8],[1,8]],4);
const methods=[
 ...Array.from({length:6},(_,i)=>extrap(i+1)),
 method("Ralston2",[[0,0],[[2,3],0]],[[1,4],[3,4]],2),
 method("SSPRK3",[[0,0,0],[1,0,0],[[1,4],[1,4],0]],[[1,6],[1,6],[2,3]],3),
 rk4,r38,
 method("backward Euler",[[1]],[1],1),
 method("implicit midpoint",[[[1,2]]],[1],2),
 method("trapezoidal",[[0,0],[[1,2],[1,2]]],[[1,2],[1,2]],2)
];
const product=xs=>xs.reduce(mul,o);
const dotSparse=(a,b)=>sum(a.flatMap((x,i)=>x[0]&&b[i][0]?[mul(x,b[i])]:[]));
function treeWeights(A,b,t){
 const phi=[],s=b.length;
 for(let u of t){
  let v=Array(s).fill(o);
  for(let j of u.cs)v=v.map((x,i)=>mul(x,dotSparse(A[i],phi[j])));
  phi.push(v);
 }
 return phi.map(v=>dotSparse(b,v));
}
function calibration(t,n){
 const roots=t.map((u,i)=>[u,i]).filter(([u])=>u.n===n),vars=[],rootChildren=[];
 function subtree(k){
  const u=t[k],child=u.cs.map(subtree),id=vars.length;
  vars.push({terms:[{a:o,child}],tree:k});return id;
 }
 for(let [u] of roots)rootChildren.push(u.cs.map(subtree));
 const descendants=vars.length,alpha=[];
 for(let l=0;l<3;l++){
  const row=roots.map((_,j)=>Q(((j+1)*(2*l+3)+l)%7-3,3*roots.length));alpha.push(row);
  vars.push({terms:row.map((a,j)=>({a,child:rootChildren[j]}))});
 }
 return {vars,alpha,roots:roots.map(([_,i])=>i),descendants};
}
function rhs(v,Y){return sum(v.terms.flatMap(q=>q.a[0]?[mul(q.a,product(q.child.map(j=>Y[j])))]:[]));}
function variableOrder(A,b,vars,h){
 const s=b.length,N=vars.length,Y=Array.from({length:s},()=>Array(N).fill(z)),K=Array.from({length:s},()=>Array(N).fill(z));
 for(let v=0;v<N;v++){
  for(let i=0;i<s;i++)K[i][v]=rhs(vars[v],Y[i]);
  for(let i=0;i<s;i++)Y[i][v]=mul(h,dotSparse(A[i],K.map(k=>k[v])));
 }
 return Array.from({length:N},(_,v)=>mul(h,dotSparse(b,K.map(k=>k[v]))));
}
function stageOrder(A,b,vars,h){
 const s=b.length,N=vars.length,K=[];
 for(let i=0;i<s;i++){
  const Y=Array.from({length:N},(_,v)=>mul(h,dotSparse(A[i].slice(0,i),K.map(k=>k[v]))));
  K.push(vars.map(v=>rhs(v,Y)));
 }
 return Array.from({length:N},(_,v)=>mul(h,dotSparse(b,K.map(k=>k[v]))));
}
let descendants=0,outputs=0,comparisons=0,orderchecks=0;
const lines=[];
for(let m of methods){
 const t=trees(m.p+1),w=treeWeights(m.A,m.b,t),cal=calibration(t,m.p+1);
 for(let i=0;i<t.length;i++)if(t[i].n<=m.p){assert(eq(mul(Q(t[i].fac),w[i]),o),"paid tree condition");orderchecks++;}
 const explicit=m.A.every((row,i)=>row.every((x,j)=>j<i||!x[0]));
 for(let h of [Q(1),Q(1,3),Q(-2,5)]){
  const y=variableOrder(m.A,m.b,cal.vars,h);
  if(explicit){const y2=stageOrder(m.A,m.b,cal.vars,h);assert(y.every((x,i)=>eq(x,y2[i])),"stage order replay");comparisons+=y.length;}
  for(let i=0;i<cal.descendants;i++){
   const u=t[cal.vars[i].tree];assert(eq(y[i],div(pow(h,u.n),Q(u.fac))),"paid descendant exact");descendants++;
  }
  for(let l=0;l<cal.alpha.length;l++){
   const trueValue=mul(pow(h,m.p+1),sum(cal.roots.map((i,j)=>div(cal.alpha[l][j],Q(t[i].fac)))));
   const expected=mul(pow(h,m.p+1),sum(cal.roots.map((i,j)=>mul(cal.alpha[l][j],sub(w[i],Q(1,t[i].fac))))));
   assert(eq(sub(y[cal.descendants+l],trueValue),expected),"simultaneous contraction");outputs++;
  }
 }
 lines.push(m.name+": "+cal.roots.length+" grade-"+(m.p+1)+" trees, "+cal.descendants+" paid descendant coordinates, 3 shared outputs.");
}
function compressed(a,b){return [{terms:[{a:o,child:[]}]},{terms:[{a:o,child:[0]}]},{terms:[{a,child:[0,0,0,0]},{a:b,child:[0,0,1]}]}];}
for(let [alpha,beta,er4,e38]of [[Q(1,2),Q(-1),z,Q(1,216)],[Q(3,4),o,Q(1,96),z]]){
 const vars=compressed(alpha,beta);
 for(let h of [o,Q(1,2),Q(-1,3)]){
  const trueZ=mul(pow(h,5),add(div(alpha,Q(5)),div(beta,Q(10))));
  for(let [m,e]of [[rk4,er4],[r38,e38]]){
   const y=stageOrder(m.A,m.b,vars,h);
   assert(eq(y[0],h)&&eq(y[1],div(pow(h,2),Q(2))),"compressed exact descendants");
   assert(eq(sub(y[2],trueZ),mul(pow(h,5),e)),"compressed reversal");
  }
 }
 lines.push("alpha="+fmt(alpha)+", beta="+fmt(beta)+": exact local z-error / h^5 = "+fmt(er4)+" (RK4), "+fmt(e38)+" (3/8).");
}
const receipt=["PASS: "+orderchecks+" paid tree identities, "+descendants+" exact descendant coordinates, "+outputs+" shared-output contractions, "+comparisons+" independent ordinary stage-loop coordinate checks.",...lines].join("\n");
if(typeof text==="function")text(receipt);else console.log(receipt);
