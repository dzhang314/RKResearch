
// Truncated multivariate polynomial rings over Q or Z/m.
function TRUNC(K,nu){
 const D=nu.reduce((a,b)=>a*b,1), strides=nu.map((_,i)=>nu.slice(0,i).reduce((a,b)=>a*b,1));
 const exps=Array.from({length:D},(_,i)=>nu.map((n,j)=>Math.floor(i/strides[j])%n));
 const table=exps.map(a=>exps.map(b=>{const c=a.map((v,i)=>v+b[i]);return c.some((v,i)=>v>=nu[i])?-1:c.reduce((s,v,i)=>s+v*strides[i],0)}));
 const z=Array(D).fill(K.z), constant=x=>{const a=z.slice();a[0]=K.fromQ(x);return a};
 const ops={z,o:constant(O),fromQ:constant,
   add:(a,b)=>a.map((x,i)=>K.add(x,b[i])),
   mul:(a,b)=>{const c=z.slice();for(let i=0;i<D;i++)if(!K.is0(a[i]))for(let j=0;j<D;j++)if(table[i][j]>=0&&!K.is0(b[j])){const k=table[i][j];c[k]=K.add(c[k],K.mul(a[i],b[j]))}return c},
   eq:(a,b)=>a.every((x,i)=>K.eq(x,b[i])),is0:a=>a.every(K.is0),
   variable:i=>{const a=z.slice();if(nu[i]>1)a[strides[i]]=K.o;return a},
   residue:a=>a[0],nu,K};
 return ops;
}
function powR(ops,a,n){let z=ops.o;for(let i=0;i<n;i++)z=ops.mul(z,a);return z}
const scalar=(ops,n,d=1)=>ops.fromQ(new Q(n,d));
function indexNil(ops,a){let v=ops.o;for(let k=1;k<=1+ops.nu.reduce((s,x)=>s+x-1,0);k++){v=ops.mul(v,a);if(ops.is0(v))return k}throw Error("not nilpotent")}
function nilLift(A,b,gamma,nu,ops,clock=null){
 const s=A.length,ids=[],rows=[],out=Array(nu.reduce((a,b)=>a+b,0)).fill(ops.z),clk=[];
 let id=0;for(let i=0;i<s;i++){ids.push(Array.from({length:nu[i]},()=>id++))}
 const d=A.map((r,i)=>subR(ops,r[i],gamma)),final=ids.map(a=>a.at(-1));
 for(let i=0;i<s;i++)for(let j=0;j<nu[i];j++){
  const k=ids[i][j],M=new Map();
  function add(h,x){if(ops.is0(x))return;const y=ops.add(M.get(h)||ops.z,x);if(ops.is0(y))M.delete(h);else M.set(h,y)}
  add(k,gamma);
  if(k!==0){for(let h=0;h<i;h++)add(final[h],A[i][h]);add(j>0?ids[i][j-1]:0,d[i])}
  const row=[...M].sort((a,b)=>a[0]-b[0]);ok(row.every(([h])=>h<=k),'triangularity');ok(ops.eq(M.get(k)||ops.z,gamma),'diagonal');
  rows.push(row);clk.push(clock?clock[i]:sumR(ops,row.map(([h,v])=>v)));
 }
 for(let i=0;i<s;i++)out[final[i]]=b[i];
 return {rows,out,clk,ids,final,d};
}
function shiftedRows(rows,gamma,ops){
 return rows.map((row,i)=>{const M=new Map(row),v=subR(ops,M.get(i)||ops.z,gamma);if(ops.is0(v))M.delete(i);else M.set(i,v);return [...M].sort((a,b)=>a[0]-b[0])});
}
const rowSums=(rows,ops)=>rows.map(row=>sumR(ops,row.map(([i,v])=>v)));
let stageChecks=0,outChecks=0,idealChecks=0,clockChecks2=0,shiftChecks2=0,largeChecks2=0,upperCases=[];
function upper(name,ops,ds,gamma,b,strict,clock=null){
 const s=ds.length,nu=ds.map(d=>indexNil(ops,d)),A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,h)=>h===i?ops.add(gamma,ds[i]):h<i?strict(i,h):ops.z));
 const L=nilLift(A,b,gamma,nu,ops,clock),S=sparseDense(A,ops),c=rowSums(S,ops);
 const Ts=new Set(sampleTrees(!!clock)); if(!clock)for(let m=9;m<=Math.min(22,4+nu.reduce((a,b)=>a+b,0));m++)Ts.add(tall(m));
 const T=[...Ts].sort((a,b)=>sizeC(a)-sizeC(b)||a.localeCompare(b));
 const F=prof(S,clock||c,T,ops),G=prof(L.rows,L.clk,T,ops);
 ok(L.rows.length===nu.reduce((a,b)=>a+b,0),'stage count');
 for(let i=0;i<s;i++)for(let j=0;j<nu[i];j++){
  const k=L.ids[i][j];
  if(clock){ok(ops.eq(L.clk[k],clock[i]),'independent clock');clockChecks2++}
  else if(k!==0){ok(ops.eq(L.clk[k],c[i]),'row-sum clock');clockChecks2++}
  for(const t of T){
   const e=subR(ops,G.get(t)[k],F.get(t)[i]);
   // Consequence of e in (delta_i^(j+1)): it is annihilated by the remaining power.
   ok(ops.is0(ops.mul(e,powR(ops,ds[i],nu[i]-j-1))),'nilpotence error ideal');idealChecks++;
   if(j+1===nu[i]){ok(ops.is0(e),'final stage equality '+name+' '+t);stageChecks++;if(sizeC(t)>8)largeChecks2++}
  }
 }
 for(const t of T){ok(ops.eq(raw(ops,b,F.get(t)),raw(ops,L.out,G.get(t))),'all-tree output '+name+' '+t);outChecks++}
 if(!clock){
   const SB=shiftedRows(S,gamma,ops),LB=shiftedRows(L.rows,gamma,ops),U=prof(SB,rowSums(SB,ops),T,ops),V=prof(LB,rowSums(LB,ops),T,ops);
   for(const t of T){ok(ops.eq(raw(ops,b,U.get(t)),raw(ops,L.out,V.get(t))),'shifted output equality');shiftChecks2++}
 }
 upperCases.push({name,sourceStages:s,indices:nu,targetStages:L.rows.length,trees:T.length,colored:!!clock});
 return {A,b,L,S,nu};
}
const add=(ops,a,b)=>ops.add(a,b), mul=(ops,a,b)=>ops.mul(a,b);
const strictPattern=(ops)=>(i,h)=>ops.add(scalar(ops,(i+2*h)%5-2),ops.mul(scalar(ops,i-h),ops.variable((i+h)%ops.nu.length)));
for(const [k,base,g] of [[1,R,0],[2,R,1],[3,MOD(17),2],[4,MOD(8),2],[5,MOD(12),6]]){
 const ops=TRUNC(base,[k]),eps=ops.variable(0),ds=[eps,ops.add(eps,powR(ops,eps,2)),ops.mul(scalar(ops,2),eps)];
 upper("shared nilpotent, k="+k,ops,ds,scalar(ops,g),[ops.o,scalar(ops,-1),ops.o],strictPattern(ops));
}
for(const [nu,base,g] of [[[1,2,4],R,1],[[2,3,2],MOD(8),2],[[3,1,2],MOD(10),0]]){
 const ops=TRUNC(base,nu),ds=nu.map((_,i)=>ops.variable(i));
 upper("individual indices "+nu.join(","),ops,ds,ops.add(scalar(ops,g),ops.variable(0)),[ops.o,scalar(ops,-2),scalar(ops,2)],strictPattern(ops));
}
for(const [k,base] of [[2,R],[3,MOD(9)],[4,MOD(6)]]){
 const ops=TRUNC(base,[k]),gamma=ops.variable(0),delta=negR(ops,gamma);
 upper("ERK to nonzero nilpotent common diagonal",ops,[delta,delta,delta],gamma,[scalar(ops,0),ops.o,scalar(ops,2)],strictPattern(ops));
}
{
 const ops=TRUNC(MOD(12),[2,3,1]),ds=ops.nu.map((_,i)=>ops.variable(i));
 upper("independent-clock colored lift",ops,ds,scalar(ops,6),[ops.o,scalar(ops,-1),ops.o],strictPattern(ops),[scalar(ops,3),ops.variable(1),scalar(ops,5)]);
}
// Exact polynomial CRT selector: g_a(a+z) has constant one; invert its Taylor series.
function padd(a,b){const n=Math.max(a.length,b.length);return Array.from({length:n},(_,i)=>(a[i]||Z).add(b[i]||Z))}
function pmul(a,b){const c=Array(a.length+b.length-1).fill(Z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=c[i+j].add(a[i].mul(b[j]));return c}
function selector(a,residues,L){
 let g=[O];for(const r of residues)if(!a.eq(r))for(let k=0;k<L;k++)g=pmul(g,[O,O.div(a.sub(r))]);
 ok(g[0].eq(O),'CRT constant');
 const h=[O];for(let k=1;k<L;k++){let v=Z;for(let j=1;j<=k;j++)v=v.add((g[j]||Z).mul(h[k-j]));h.push(v.neg())}
 const z=pmul(g,h);let p=[Z];for(let k=z.length-1;k>=0;k--)p=padd(pmul(p,[a.neg(),O]),[z[k]]);
 while(p.length>1&&p.at(-1).eq(Z))p.pop();return p;
}
function peval(p,x,ops){let y=ops.z;for(let i=p.length-1;i>=0;i--)y=ops.add(ops.mul(y,x),ops.fromQ(p[i]));return y}
function marked(rows,b,D,k,ops){let v=D.slice();for(let j=1;j<k;j++)v=rows.map((row,i)=>ops.mul(D[i],sumR(ops,row.map(([h,a])=>ops.mul(a,v[h])))));return raw(ops,b,v)}
function decTree(ms){let t=mk(Array(ms.at(-1)).fill(LEAF));for(let j=ms.length-2;j>=0;j--)t=mk([t,...Array(ms[j]).fill(LEAF)]);return t}
function oneProfile(rows,t,ops,cache){
 if(cache.has(t))return cache.get(t);
 let v=Array(rows.length).fill(ops.o);for(const u of ch(t)){const a=oneProfile(rows,u,ops,cache),w=rows.map(row=>sumR(ops,row.map(([h,c])=>ops.mul(c,a[h]))));v=v.map((z,i)=>ops.mul(z,w[i]))}
 cache.set(t,v);return v;
}
let crtChecks=0,sharpWitnesses=0,markedExpansionTerms=0,selectorDegreeChecks=0,markedHeightChecks=0,sharpCases=[];
function sharpTest(ops,ds,gamma,nu,Lpow,expand=false){
 const s=ds.length,A=Array.from({length:s},(_,i)=>Array.from({length:s},(_,h)=>h===i?ops.add(gamma,ds[i]):h===0&&i>0?scalar(ops,i):ops.z)),b=Array(s).fill(scalar(ops,1,s));
 const N=nilLift(A,b,gamma,nu,ops),SB=shiftedRows(sparseDense(A,ops),gamma,ops),TB=shiftedRows(N.rows,gamma,ops),sc=rowSums(SB,ops),tc=rowSums(TB,ops);
 const rs=Array.from({length:s},(_,i)=>q(i));
 const extras=expand?[]:[new Q(-2n,3n),q(s+1)],res=[...rs,...extras];
 for(let i=0;i<s;i++){
  const a=rs[i],p=selector(a,res,Lpow),D1=sc.map(c=>peval(p,c,ops)),D2=tc.map(c=>peval(p,c,ops));
  ok(p.length<=Lpow*res.length,'finite selector degree');selectorDegreeChecks++;
  for(const [cs,D] of [[sc,D1],[tc,D2]])for(let j=0;j<cs.length;j++){ok(ops.eq(D[j],ops.residue(cs[j]).eq(a)?ops.o:ops.z),'CRT exact selector');crtChecks++}
  for(const r of extras){const c=ops.add(ops.fromQ(r),ops.variable(0));ok(ops.is0(peval(p,c,ops)),'extra residue selector');crtChecks++}
  const expected=ops.mul(scalar(ops,1,s),powR(ops,ds[i],nu[i]-1)),u=marked(SB,b,D1,nu[i],ops),v=marked(TB,N.out,D2,nu[i],ops);
  ok(!ops.is0(expected)&&ops.eq(u,expected)&&ops.eq(v,expected),'nonzero sharp marked path');
  ok(D2.filter(x=>!ops.is0(x)).length===nu[i],'attaining class count');sharpWitnesses++;
  // Independently expand the marked path into ordinary decorated-tree weights on small cases.
  if(expand){
   for(const [rows,weights,target] of [[SB,b,u],[TB,N.out,v]]){
    let total=ops.z;const cache=new Map();
    function go(ms,c){if(ms.length===nu[i]){const t=decTree(ms);ok(ht(t)<=nu[i]&&sz(t)<=nu[i]*Lpow*res.length,'finite marked height and grade');markedHeightChecks++;const w=raw(ops,weights,oneProfile(rows,t,ops,cache));total=ops.add(total,ops.mul(ops.fromQ(c),w));markedExpansionTerms++;return}
     for(let j=0;j<p.length;j++)if(p[j].n!==0n)go([...ms,j],c.mul(p[j]));}
    go([],O);ok(ops.eq(total,target),'marked path tree expansion');
   }
  }
 }
 sharpCases.push({sourceStages:s,indices:nu,idealExponent:Lpow,attainingStages:N.rows.length,expanded:expand});
}
for(const [s,k,g,expand] of [[1,1,0,false],[3,1,1,false],[2,2,0,true],[2,3,1,true],[3,4,1,false],[4,3,0,false],[2,5,0,false]]){
 const ops=TRUNC(R,[k]),d=ops.variable(0),gamma=g===0&&k>1?negR(ops,d):scalar(ops,g);
 sharpTest(ops,Array(s).fill(d),gamma,Array(s).fill(k),k,expand);
}
for(const nu of [[1,2],[2,3],[1,3,2],[2,2,3],[1,1,1,2]]){
 const ops=TRUNC(R,nu),ds=nu.map((_,i)=>ops.variable(i));sharpTest(ops,ds,ops.add(ops.o,ds[0]),nu,1+nu.reduce((s,k)=>s+k-1,0),false);
}
const receipt={status:"PASS",upperCases,stageChecks,outChecks,idealAnnihilatorChecks:idealChecks,clockChecks:clockChecks2,shiftedOutputChecks:shiftChecks2,largerThanEightStageChecks:largeChecks2,sharpCases,crtChecks,nonzeroMarkedWitnesses:sharpWitnesses,expandedOrdinaryTreeTerms:markedExpansionTerms,selectorDegreeChecks,markedHeightAndGradeChecks:markedHeightChecks};
