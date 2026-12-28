#!/usr/bin/env node
// Shared exact derivative engine; either characterize the second-order
// obstruction at two seeds, or produce the paid seven-stage precursor.
const seeds=[{"name":"RKR7p6","p":6,"n":7,"A":[[],["320/960"],["0/960","640/960"],["80/960","320/960","-80/960"],["1680/960","-8640/960","2160/960","5760/960"],["-45/960","1080/960","-135/960","-405/960","-15/960"],["-15600/960","77760/960","2160/960","-31680/960","-960/960","-30720/960"]],"b":["88/960","0/960","648/960","648/960","80/960","-512/960","8/960"]},{"name":"Butcher7","p":6,"n":7,"A":[[],["1/3"],[0,"2/3"],["1/12","1/3","-1/12"],["-1/16","9/8","-3/16","-3/8"],[0,"9/8","-3/8","-3/4","1/2"],["9/44","-9/11","63/44","18/11",0,"-16/11"]],"b":["11/120",0,"27/40","27/40","-4/15","-4/15","11/120"]}];
const obstruction=process.argv.includes("--obstruction");
const data=obstruction?seeds:seeds.slice(0,1),results=[],print=console.log;
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function f(a,b=1n){let d=gcd(a,b)*(b<0n?-1n:1n);return [a/d,b/d]}
const F=x=>{let [a,b="1"]=String(x).split("/");return f(BigInt(a),BigInt(b))}, str=([a,b])=>String(a)+(b===1n?"":"/"+b),add=([a,b],[c,d])=>f(a*d+b*c,b*d),mul=([a,b],[c,d])=>f(a*c,b*d),div=([a,b],[c,d])=>f(a*d,b*c),neg=([a,b])=>[-a,b],Z=F(0),U=F(1);
let by=[[],["()"]];let children=new Map([["()",[]]]);for(let k=2;k<=7;k++){let pool=by.slice(1).flat().sort(), z=[];function go(left,lo,cs){if(!left){let s="("+cs.join("")+")";z.push(s);children.set(s,cs);return}for(let i=lo;i<pool.length;i++){let q=pool[i].length/2;if(q<=left)go(left-q,i,[...cs,pool[i]])}}go(k-1,0,[]);by.push(z)}
for (const row of data) {
 let {name,p,n,A,b}=row;
 const vb=Array.from({length:n},(_,i)=>[n,i]), va=A.flatMap((r,i)=>r.map((_,j)=>[i,j])), vs=[...va,...vb], dim=vs.length, zero=()=>Array(dim).fill(0);
 const flatten=(a,b)=>[...a.flat(),...b];
 const a0=flatten(A,b);
 let trees=by.slice(1,p+1).flat(), N=trees.length;
 if(N!==37||dim!==28)throw Error("tree/direction count");
 const unit=[...Array(n)].map(()=>1n);
 function jet(cols,K,diag=true,extraTrees=[]) {
  let H=1n;for(let c of cols)for(let x of c){let [,d]=F(x);H=H*d/gcd(H,d)}
  const sc=x=>{let [a,b]=F(x);return a*(H/b)}, X=cols.map((c,k)=>{let d=c.map(sc),P=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j&&k===1&&diag?(Array.isArray(diag)?BigInt(diag[i])*H:H):0n));va.forEach(([i,j],t)=>P[i][j]=d[t]);return [P,d.slice(va.length)]});
  function pm(a,b){let out=Array(K+1).fill(0n);for(let j=0;j<=K;j++)for(let h=0;h<=j;h++)out[j]+=a[h]*b[j-h];return out}
  let cache=new Map, one=[1n,...Array(K).fill(0n)];
  function stage(t){if(cache.has(t))return cache.get(t);let w=unit.map(()=>one);for(let c of children.get(t)){let v=stage(c);w=w.map((wi,i)=>{let a=Array(K+1).fill(0n);for(let k=0;k<=K;k++)for(let j=0;j<=k;j++)for(let h=0;h<n;h++)a[k]+=X[j][0][i][h]*v[h][k-j];return pm(wi,a)})}cache.set(t,w);return w}
  return [...trees,...extraTrees].map(t=>{let v=stage(t),a=Array(K+1).fill(0n);for(let k=0;k<=K;k++)for(let j=0;j<=k;j++)for(let h=0;h<n;h++)a[k]+=X[j][1][h]*v[h][k-j];return a.map(u=>f(u,H**BigInt(t.length/2)))});
 }
 function factorial(t){return children.get(t).reduce((a,u)=>a*factorial(u),BigInt(t.length/2));}
 if(jet([a0],0,false).some((v,i)=>v[0][0]*factorial(trees[i])!==v[0][1]))throw Error("seed order");
 let L=vs.map((_,i)=>jet([a0,vs.map((_,j)=>+(i===j))],1,false).map(j=>j[1]));
 function solve(rhs) {
  let M=rhs.map((v,i)=>[...L.map(c=>c[i]),v]), ix=0, piv=[], tags=trees.slice(), ixes=[];
  for(let j=0;j<dim;j++){let k=M.findIndex((r,i)=>i>=ix&&r[j][0]);if(k<0)continue;[M[k],M[ix]]=[M[ix],M[k]];[tags[k],tags[ix]]=[tags[ix],tags[k]];ixes.push(tags[ix]);let a=M[ix][j];M[ix]=M[ix].map(x=>div(x,a));for(let i=ix+1;i<N;i++)if(M[i][j][0]){let c=M[i][j];for(let k=j;k<=dim;k++)M[i][k]=add(M[i][k],neg(mul(c,M[ix][k])))}piv.push(j);ix++}
  let bad=M.slice(ix).flatMap((r,i)=>r[dim][0]?[[tags[ix+i],str(r[dim])]]:[]);
  let s=Array(dim).fill(Z);
  if(!bad.length){for(let i=ix-1;i>=0;i--){let x=M[i][dim];for(let j=piv[i]+1;j<dim;j++)x=add(x,neg(mul(s[j],M[i][j])));s[piv[i]]=x}}
  let free=vs.map((x,j)=>j).filter(j=>!piv.includes(j));let basis=free.map(j=>{let w=Array(dim).fill(Z);w[j]=U;for(let i=ix-1;i>=0;i--){let x=Z;for(let j=piv[i]+1;j<dim;j++)x=add(x,neg(mul(w[j],M[i][j])));w[piv[i]]=x}return w});return {bad,s:s.map(str),rank:ix,ixes,basis,free};
 }

 if(obstruction){
 let S=solve(Array(N).fill(Z));
 if(S.rank!==24||S.basis.length!==4)throw Error("derivative rank");
 let base=[];
 for(let k=0;k<n;k++){
  let d1=solve(jet([a0,zero()],1,Array.from({length:n},(_,j)=>+(j===k))).map(j=>neg(j[1])));
  if(d1.bad.length)throw Error("first obstruction");
  base.push(d1.s.map(F));
 }
 base.push(...S.basis);
 const d=base.length, E=i=>Array.from({length:d},(_,j)=>+(j===i));
 function run(j){
  let x=a0.map((_,k)=>str(base.reduce((a,b,l)=>add(a,mul(F(j[l]),b[k])),Z)));
  return new Map(solve(jet([a0,x,zero()],2,j.slice(0,n)).map(t=>neg(t[2]))).bad.map(([z,v])=>[z,F(v)]));
 }
 let diag=Array.from({length:d},(_,i)=>run(E(i))), all={};
 const set=(tag,i,j,val)=>{if(val[0]){if(!all[tag])all[tag]=[];all[tag].push([i,j,str(val)])}};
 for(let i=0;i<d;i++)for(let [tag,v] of diag[i])set(tag,i,i,v);
 for(let i=0;i<d;i++)for(let j=i+1;j<d;j++){
   let M=run(E(i).map((a,k)=>a+(k===j)));
   for(let tag of new Set([...diag[i].keys(),...diag[j].keys(),...M.keys()]))set(tag,i,j,add(M.get(tag)??Z,neg(add(diag[i].get(tag)??Z,diag[j].get(tag)??Z))));
 }
 const expected=name==="RKR7p6"?["-49/36","-49/72"]:["1/36","1/72"];
 if(d!==11||JSON.stringify(all)!==JSON.stringify({"(((()))(()))":[[0,0,expected[0]]],"((()())(()))":[[0,0,expected[1]]]}))throw Error("quadratic obstruction changed");
 print({name,d,all});results.push({name,d,all});
 }else{
 function strip(d){for(let q of [2n,3n,5n])while(d%q===0n)d/=q;return d}
 function den(x){return x.map(a=>strip(a[1])).reduce((a,b)=>a*b/gcd(a,b),1n)}
 function local(rhs,q){
  let M=rhs.map((v,i)=>[...L.map(c=>c[i]),v]),pos=M.map((_,i)=>i),ix=0,piv=[],seen=new Set;
  function v(x){if(!x[0])return Infinity;let a=x[0],b=x[1],z=0;if(!q)return 0;
   while(a%q===0n){z++;a/=q}while(b%q===0n){z--;b/=q}return z}
  while(ix<M.length){
   let low=Infinity,ri=-1,cj=-1;
   out:for(let i=ix;i<M.length;i++)for(let j=0;j<dim;j++)if(!seen.has(j)){let k=v(M[i][j]);if(k<low){low=k;ri=i;cj=j;if(!k)break out}}
   if(ri<0)break;
   [M[ix],M[ri]]=[M[ri],M[ix]];let a=M[ix][cj];M[ix]=M[ix].map(x=>div(x,a));if(v(M[ix][dim])<0)return null;
   for(let i=ix+1;i<M.length;i++)if(M[i][cj][0]){let a=M[i][cj];M[i]=M[i].map((x,k)=>add(x,neg(mul(a,M[ix][k]))))}
   piv.push(cj);seen.add(cj);ix++;
  }
  if(M.slice(ix).some(r=>r[dim][0]))return null;
  let a=Array(dim).fill(Z);for(let k=ix-1;k>=0;k--)a[piv[k]]=M[k].slice(0,dim).reduce((s,x,j)=>add(s,neg(mul(x,a[j]))),M[k][dim]);
  if(a.some(x=>v(x)<0))throw Error("invalid local solution");
  return a;
 }
 function psolve(rhs){
  let ans=solve(rhs);if(ans.bad.length)return null;
  let x=ans.s.map(F),d=den(x), start=d,temp=d,ps=[];
  for(let q=7n;q*q<=temp;q++)if(temp%q===0n){ps.push(q);while(temp%q===0n)temp/=q}if(temp!==1n)ps.push(temp);
  for(let q of ps)if(d%q===0n){
   let y=local(rhs,q);if(!y){print({badQ:String(q)});return null}
   let e=den(y),g=gcd(d,e);
   function eg(a,b){if(!b)return[1n,0n];let [x,y]=eg(b,a%b);return[y,x-a/b*y]}
   let [u,v]=eg(d,e);x=x.map((z,j)=>div(add(mul(z,f(u*d)),mul(y[j],f(v*e))),f(g)));d=den(x);
  }
  if(d!==1n)throw Error("unpaid");
  print({unpaidBefore:String(start)});return x.map(str);
 }
 let diag=Array.from({length:n},(_,i)=>+(i!==0)), cols=[a0];
 for(let k=1;k<=16;k++){
  let y=psolve(jet([...cols,zero()],k,diag).map(j=>neg(j[k])));
  print({name,k,success:!!y});if(!y)throw Error("paid jet failure");cols.push(y);
  if(jet(cols,k,diag).some(j=>j.slice(1).some(x=>x[0])))throw Error("bad verify");
 }
 results.push({name,A,b,diag,cols,vs});
 }
}
console.log(JSON.stringify(results));
