// Exact replay for inverse-free prescribed-diagonal height lifting.
// Run: node verify.js
const ok=(b,m)=>{if(!b)throw Error(m||'check failed')};
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a}
class Q{
  constructor(n=0n,d=1n){n=BigInt(n);d=BigInt(d);ok(d!==0n,'zero denominator');if(d<0n){n=-n;d=-d}const g=gcd(n,d);this.n=n/g;this.d=d/g}
  add(b){return new Q(this.n*b.d+b.n*this.d,this.d*b.d)}
  neg(){return new Q(-this.n,this.d)}
  sub(b){return this.add(b.neg())}
  mul(b){return new Q(this.n*b.n,this.d*b.d)}
  div(b){return new Q(this.n*b.d,this.d*b.n)}
  pow(k){return new Q(this.n**BigInt(k),this.d**BigInt(k))}
  eq(b){return this.n===b.n&&this.d===b.d}
  toString(){return this.d===1n?String(this.n):this.n+'/'+this.d}
}
const q=x=>x instanceof Q?x:new Q(x);
const Z=q(0),O=q(1);
const R={z:Z,o:O,fromQ:q,add:(a,b)=>a.add(b),mul:(a,b)=>a.mul(b),eq:(a,b)=>a.eq(b),is0:a=>a.n===0n};
function MOD(p){
  p=BigInt(p);const norm=x=>(x%p+p)%p;
  const inv=x=>{x=norm(x);let a=x,b=p,u=1n,v=0n;while(b){let k=a/b;[a,b]=[b,a-k*b];[u,v]=[v,u-k*v]}ok(a===1n,'nonunit denominator mod '+p);return norm(u)};
  return {z:0n,o:1n,p,fromQ:x=>{x=q(x);return norm(x.n*inv(x.d))},add:(a,b)=>norm(a+b),mul:(a,b)=>norm(a*b),sub:(a,b)=>norm(a-b),inv,eq:(a,b)=>a===b,is0:a=>a===0n};
}
function QUAD(D){
  return {z:[Z,Z],o:[O,Z],fromQ:x=>[q(x),Z],
    add:(a,b)=>[a[0].add(b[0]),a[1].add(b[1])],
    mul:(a,b)=>[a[0].mul(b[0]).add(D.mul(a[1]).mul(b[1])),a[0].mul(b[1]).add(a[1].mul(b[0]))],
    eq:(a,b)=>a[0].eq(b[0])&&a[1].eq(b[1]),is0:a=>a[0].n===0n&&a[1].n===0n};
}
const fmem=[1n];function fac(k){while(fmem.length<=k)fmem.push(fmem.at(-1)*BigInt(fmem.length));return fmem[k]}
const bin=(n,k)=>fac(n)/(fac(k)*fac(n-k));
const LEAF='()';
const childrenMem=new Map(),sizeMem=new Map(),sigMem=new Map();
function ch(t){
  if(childrenMem.has(t))return childrenMem.get(t);
  let a=[],l=0,start=1;
  for(let i=1;i<t.length-1;i++){if(t[i]==='(')l++;else l--;if(l===0){a.push(t.slice(start,i+1));start=i+1}}
  childrenMem.set(t,a);return a;
}
function mk(a){return '('+a.slice().sort().join('')+')'}
function sz(t){if(!sizeMem.has(t))sizeMem.set(t,[...t].filter(c=>c==='(').length);return sizeMem.get(t)}
const order=(a,b)=>sz(a)-sz(b)||a.localeCompare(b);
function counts(a){let M=new Map();for(const x of a)M.set(x,(M.get(x)||0)+1);return M}
function sig(t){if(!sigMem.has(t)){let v=1n;for(const [u,m] of counts(ch(t)))v*=fac(m)*sig(u)**BigInt(m);sigMem.set(t,v)}return sigMem.get(t)}
const chain=[null,LEAF];function tall(n){while(chain.length<=n)chain.push(mk([chain.at(-1)]));return chain[n]}
const grades=[[],[LEAF]];
function through(n){
  while(grades.length<=n){
    const k=grades.length,prev=grades.flat(),a=[];
    function rec(rem,i,kids){if(!rem){a.push(mk(kids));return}for(let j=i;j<prev.length;j++){const w=sz(prev[j]);if(w>rem)break;rec(rem-w,j,[...kids,prev[j]])}}
    rec(k-1,0,[]);a.sort();ok(new Set(a).size===a.length,'duplicate tree');grades.push(a);
  }
  return grades.slice(0,n+1).flat();
}
const known=[0,1,1,2,4,9,20,48,115,286,719];through(10);
for(let n=1;n<=10;n++)ok(grades[n].length===known[n],'tree count '+n);


// Exact inverse-free height lifting, arbitrary source matrices and rings.
const negR=(ops,x)=>ops.mul(ops.fromQ(q(-1)),x);
const subR=(ops,x,y)=>ops.add(x,negR(ops,y));
const sumR=(ops,x)=>x.reduce((a,b)=>ops.add(a,b),ops.z);
const valQ=x=>Array.isArray(x)?new Q(BigInt(x[0]),BigInt(x[1])):q(x);
const rkey=x=>x.toString();
const TIME='T';
const childCache=new Map(),sizeCache=new Map(),heightCache=new Map();
function kids(t){
 if(childCache.has(t))return childCache.get(t);if(t===TIME)return [];
 let a=[],i=1;while(i<t.length-1){if(t[i]===TIME){a.push(TIME);i++;continue}
  const st=i;let d=0;do{if(t[i]==='(')d++;else if(t[i]===')')d--;i++;}while(d);a.push(t.slice(st,i));}
 childCache.set(t,a);return a;
}
function sizeC(t){if(!sizeCache.has(t))sizeCache.set(t,t===TIME?1:1+kids(t).reduce((s,u)=>s+sizeC(u),0));return sizeCache.get(t)}
function ht(t){if(!heightCache.has(t))heightCache.set(t,kids(t).length?1+Math.max(...kids(t).map(ht)):0);return heightCache.get(t)}
const mkC=a=>'('+a.slice().sort().join('')+')';
let coloredGrades=[[],[LEAF]];
function coloredThrough(n){
 while(coloredGrades.length<=n){
  const k=coloredGrades.length,prev=[TIME,...coloredGrades.flat()].sort((a,b)=>sizeC(a)-sizeC(b)||a.localeCompare(b)),a=[];
  function rec(rem,i,cs){if(!rem){a.push(mkC(cs));return}for(let j=i;j<prev.length;j++){const w=sizeC(prev[j]);if(w>rem)break;rec(rem-w,j,[...cs,prev[j]])}}
  rec(k-1,0,[]);a.sort();ok(new Set(a).size===a.length,'colored duplicate');coloredGrades.push(a);
 }
 return coloredGrades.slice(0,n+1).flat();
}
ok(coloredThrough(6).length===166,'colored tree count');
function sampleTrees(colored){
 const Ts=new Set(colored?coloredThrough(6):through(8));
 function add(t){if(t===TIME||Ts.has(t))return;Ts.add(t);for(const u of kids(t))add(u)}
 const wide=mkC(Array(31).fill(colored?TIME:LEAF)),b=mkC(Array(5).fill(colored?TIME:LEAF));
 add(wide);add(mkC([wide,wide,b]));add(mkC(Array(9).fill(b)));
 let t=mkC([b,b,LEAF]);for(let k=0;k<5;k++){add(t);t=mkC([t,b,LEAF]);}
 return [...Ts].sort((a,b)=>sizeC(a)-sizeC(b)||a.localeCompare(b));
}
function lift(A,b,gamma,H,ops,independent=null,baseClock=null,merge=true){
 const s=A.length,dist=Array(s).fill(Infinity),todo=[];
 for(let i=0;i<s;i++)if(!ops.is0(b[i])){dist[i]=0;todo.push(i)}
 for(let k=0;k<todo.length;k++){const i=todo[k];for(let j=0;j<s;j++)if(!ops.is0(A[i][j])&&dist[j]>dist[i]+1){dist[j]=dist[i]+1;todo.push(j)}}
 const demand=dist.map(d=>d===Infinity?0:Math.max(0,H-d));
 const ids=Array.from({length:s},()=>[0]);
 const strict=[[]],rows=[[[0,gamma]]],clk=[independent?baseClock:gamma],created=[0];
 function key(row,c){return row.map(([j,x])=>j+':'+rkey(x)).join(',')+(independent?'|c='+rkey(c):'')}
 const lookup=new Map([[key([],clk[0]),0]]);
 function accum(M,j,x){if(ops.is0(x))return;const v=ops.add(M.get(j)||ops.z,x);if(ops.is0(v))M.delete(j);else M.set(j,v)}
 for(let k=1;k<=H;k++)for(let i=0;i<s;i++)if(demand[i]>=k){
  const M=new Map();
  for(let j=0;j<s;j++)if(!ops.is0(A[i][j])){ok(ids[j][k-1]!==undefined,'demand closure');accum(M,ids[j][k-1],A[i][j]);}
  accum(M,ids[i][k-1],negR(ops,gamma));
  const row=[...M].sort((a,b)=>a[0]-b[0]),c=independent?independent[i]:sumR(ops,A[i]),k0=key(row,c);
  let id=merge?lookup.get(k0):undefined;
  if(id===undefined){id=rows.length;strict.push(row);rows.push([...row,[id,gamma]]);clk.push(c);created.push(k);lookup.set(k0,id)}
  else {ok(strict[id].length===row.length&&strict[id].every(([j,x],a)=>j===row[a][0]&&ops.eq(x,row[a][1])),'exact shared strict row');ok(ops.eq(clk[id],c),'shared clock');}
  ids[i][k]=id;
 }
 const out=Array(rows.length).fill(ops.z);
 for(let i=0;i<s;i++)if(!ops.is0(b[i])){ok(ids[i][H]!==undefined,'output demand');out[ids[i][H]]=ops.add(out[ids[i][H]],b[i]);}
 const bound=1+demand.reduce((a,b)=>a+b,0),depth=[];
 ok(rows.length<=bound,'demand stage bound');
 for(let i=0;i<rows.length;i++){
  ok(rows[i].filter(([j])=>j===i).length===1&&ops.eq(rows[i].find(([j])=>j===i)[1],gamma),'common diagonal');
  depth.push(strict[i].reduce((d,[j,x])=>{ok(j<i&&!ops.is0(x),'strict predecessor');return Math.max(d,depth[j]+1)},0));
  ok(depth[i]<=created[i]&&depth[i]<=H,'bounded depth');
 }
 return {rows,strict,clk,ids,demand,out,depth,bound};
}
function prof(rows,clks,Ts,ops){
 const F=new Map(),AF=new Map(),s=rows.length;
 for(const t of Ts){
  let x=Array(s).fill(ops.o);
  for(const u of kids(t)){
   const y=u===TIME?clks:AF.get(u);ok(y,'tree closure');
   x=x.map((a,i)=>ops.mul(a,y[i]));
  }
  F.set(t,x);AF.set(t,rows.map(row=>sumR(ops,row.map(([j,a])=>ops.mul(a,x[j])))));
 }
 return F;
}
const sparseDense=(A,ops)=>A.map(row=>row.flatMap((v,j)=>ops.is0(v)?[]:[[j,v]]));
const raw=(ops,b,v)=>sumR(ops,b.map((x,i)=>ops.mul(x,v[i])));
let stageCoordinates=0,outputCoordinates=0,largeHeightCoordinates=0,clockChecks=0,sharpChecks=0;
const receipts=[];
function test({name,A,b,gamma,H,ops=R,independent=null,baseClock=0,colored=false,sharp=false}){
 A=A.map(r=>r.map(x=>ops.fromQ(valQ(x))));b=b.map(x=>ops.fromQ(valQ(x)));gamma=ops.fromQ(valQ(gamma));
 independent=independent&&independent.map(x=>ops.fromQ(valQ(x)));baseClock=ops.fromQ(valQ(baseClock));
 const L=lift(A,b,gamma,H,ops,independent,baseClock,true),U=lift(A,b,gamma,H,ops,independent,baseClock,false);
 ok(U.rows.length===L.bound,'unshared demand exact count');
 const c=A.map(r=>sumR(ops,r)),origClock=independent||c;
 const Ts=sampleTrees(colored),F=prof(sparseDense(A,ops),origClock,Ts,ops),G=prof(L.rows,L.clk,Ts,ops);
 // Explicitly compare every eligible conceptual stage, including the shared base.
 for(let i=0;i<A.length;i++)for(let k=0;k<=L.demand[i];k++){
  const idx=L.ids[i][k];
  if(k>0){
   ok(ops.eq(sumR(ops,L.rows[idx].map(([j,a])=>a)),c[i]),'row sum preserved');clockChecks++;
   if(independent){ok(ops.eq(L.clk[idx],independent[i]),'independent clock preserved');clockChecks++}
   const nnz=A[i].filter(v=>!ops.is0(v)).length;
   ok(L.strict[idx].length<=(ops.eq(A[i][i],gamma)?A[i].filter((v,j)=>j!==i&&!ops.is0(v)).length:nnz+1),'tap bound');
  }
  for(const t of Ts)if(ht(t)<=k){
   ok(ops.eq(G.get(t)[idx],F.get(t)[i]),'stage height replication '+name+' '+i+' '+k+' '+t);
   stageCoordinates++;if(sizeC(t)>H+1)largeHeightCoordinates++;
  }
 }
 for(const t of Ts)if(ht(t)<=H){
  ok(ops.eq(raw(ops,b,F.get(t)),raw(ops,L.out,G.get(t))),'output height replication '+name+' '+t);outputCoordinates++;
  if(sizeC(t)>H+1)largeHeightCoordinates++;
 }
 if(sharp){
  ok(A.length===1&&ops.eq(b[0],ops.o),'one-stage source');
  let v=Array(L.rows.length).fill(ops.o),d=subR(ops,A[0][0],gamma),expected=ops.o;
  for(let j=0;j<H;j++){
   v=L.strict.map(row=>sumR(ops,row.map(([k,a])=>ops.mul(a,v[k]))));
   expected=ops.mul(expected,d);
  }
  ok(!ops.is0(expected)&&ops.eq(raw(ops,L.out,v),expected),'sharp shifted chain');
  ok(L.rows.length===H+1&&Math.max(...L.depth)===H,'sharp stage/depth');sharpChecks+=3;
 }
 receipts.push({name,ring:ops===R?'Q':'Z/'+ops.p.toString(),sourceStages:A.length,height:H,
   ordinaryUnprunedBound:1+H*A.length,demandBound:L.bound,sharedStages:L.rows.length,
   maxDepth:Math.max(...L.depth),colored,independent:!!independent,sharp});
}
const rkA=[[0,0,0,0],[[1,2],0,0,0],[0,[1,2],0,0],[0,0,1,0]],rkb=[[1,6],[1,3],[1,3],[1,6]];
test({name:'classical RK4 profile',A:rkA,b:rkb,gamma:1,H:4});
test({name:'trapezoidal source',A:[[0,0],[[1,2],[1,2]]],b:[[1,2],[1,2]],gamma:[-2,3],H:5});
test({name:'cyclic rational source',A:[[[1,2],[1,3]],[[-1,4],[2,3]]],b:[[2,3],[1,3]],gamma:[3,5],H:5});
test({name:'partial-live cyclic source',A:[[1,0,0,0,0],[2,-1,1,0,0],[0,1,2,0,0],[0,0,0,1,1],[0,0,0,-2,0]],b:[0,0,1,0,0],gamma:2,H:5});
const chains=16,CA=Array.from({length:chains},(_,i)=>Array.from({length:chains},(_,j)=>i===j+1?1:0));
test({name:'long one-output chain',A:CA,b:Array.from({length:chains},(_,i)=>i===chains-1?1:0),gamma:2,H:6});
test({name:'all-zero output',A:[[1,2],[3,4]],b:[0,0],gamma:1,H:4});
test({name:'height zero',A:[[1,2],[3,4]],b:[2,-1],gamma:3,H:0});
const MA=[[1,2,-1],[3,-2,1],[0,3,2]],MB=[1,0,-1];
for(const [p,g,H] of [[8,2,5],[12,6,6],[25,5,5],[2,1,4],[3,1,5],[6,0,4]]){
 test({name:'composite/small ring cyclic',A:MA,b:MB,gamma:g,H,ops:MOD(p)});
}
test({name:'distinct independent clocks on identical source rows',A:[[0,0,0],[1,0,0],[1,0,0]],b:[0,1,1],gamma:1,H:3,
 independent:[2,3,4],baseClock:0,colored:true});
test({name:'colored cyclic zero-divisor diagonal',A:MA,b:[2,0,1],gamma:2,H:4,ops:MOD(8),independent:[0,3,5],baseClock:1,colored:true});
test({name:'consistent colored RK4',A:rkA,b:rkb,gamma:1,H:4,colored:true});
for(let H=1;H<=6;H++){
 test({name:'sharp Euler-to-common-diagonal',A:[[0]],b:[1],gamma:1,H,sharp:true});
 test({name:'sharp implicit-to-explicit',A:[[1]],b:[1],gamma:0,H,sharp:true});
}
test({name:'sharp one-stage composite ring',A:[[1]],b:[1],gamma:2,H:5,ops:MOD(8),sharp:true});
const liftReceipt={status:'PASS',cases:receipts.length,stageCoordinates,outputCoordinates,largeHeightCoordinates,clockChecks,sharpChecks,receipts};
console.log(JSON.stringify(liftReceipt,null,2));
