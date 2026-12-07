// Exact replay for sharp rooted-divisor correction support.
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
const rootSum=(a,b)=>mk([...ch(a),...ch(b)]);
function accum(M,k,v){v=(M.get(k)||0n)+v;if(v===0n)M.delete(k);else M.set(k,v)}
const leafMem=new Map();
function leafIE(t){
  if(leafMem.has(t))return leafMem.get(t);
  let M=new Map([[LEAF,1n]]);
  for(const u of ch(t)){
    const opts=u===LEAF?[[LEAF,1n],[null,-1n]]:[...leafIE(u)];
    const next=new Map();
    for(const [a,c] of M)for(const [b,d] of opts)accum(next,b===null?a:mk([...ch(a),b]),c*d);
    M=next;
  }
  leafMem.set(t,M);return M;
}
function edgeIE(t){
  const kids=[];
  function visit(s){const i=kids.length;let a=[];kids.push(a);for(const u of ch(s))a.push(visit(u));return i}
  visit(t);
  const E=kids.length-1,M=new Map();
  for(let mask=0;mask<(1<<E);mask++){
    let m=mask,pop=0;while(m){pop+=m&1;m>>>=1}
    function root(v){return mk(kids[v].filter(j=>((mask>>(j-1))&1)!==0).map(root))}
    accum(M,root(0),(E-pop)%2?-1n:1n)
  }
  return M;
}
let edgeMasks=0,leafTerms=0;
for(const t of through(8)){
  const a=edgeIE(t),b=leafIE(t);edgeMasks+=1<<(sz(t)-1);leafTerms+=b.size;
  ok(a.size===b.size,'leaf IE size '+t);
  for(const [s,v] of a)ok(b.get(s)===v,'leaf IE coefficient '+t+' '+s);
}
function closure(seeds){
  const S=new Set();function visit(t){if(S.has(t))return;S.add(t);for(const u of ch(t))visit(u)}
  for(const t of seeds)visit(t);return [...S].sort(order);
}
function lib(P){
  const index=new Map(P.map((t,i)=>[t,i]));
  const rows=P.map(t=>[...counts(ch(t))].map(([u,m])=>{ok(index.has(u),'missing child');return [index.get(u),q(m)]}));
  for(let i=0;i<rows.length;i++)for(const [j] of rows[i])ok(j<i,'nonexplicit precursor');
  return {rows,index};
}
function native(rows,ops){return rows.map(row=>row.map(([j,a])=>[j,ops.fromQ(a)]))}
function profiles(rows,Ts,ops){
  const F=new Map(),AF=new Map(),s=rows.length;
  for(const t of Ts){
    if(F.has(t))continue;
    let z=Array(s).fill(ops.o);
    for(const v of ch(t)){ok(AF.has(v),'profile order '+v);const y=AF.get(v);z=z.map((x,i)=>ops.mul(x,y[i]))}
    F.set(t,z);
    AF.set(t,rows.map(row=>row.reduce((v,[j,a])=>ops.add(v,ops.mul(a,z[j])),ops.z)));
  }
  return F;
}
function pair(w,z,ops){return w.reduce((v,[j,a])=>ops.add(v,ops.mul(a,z[j])),ops.z)}
function wnative(w,ops){return w.map(([j,a])=>[j,ops.fromQ(a)])}
function inputs(n){return [...through(n),...Array.from({length:4},(_,i)=>tall(n+i+1))]}
function box(m,fn,i=0,k=[]){if(i===m.length){fn(k);return}for(let a=0;a<=m[i];a++)box(m,fn,i+1,[...k,a])}
function gridLib(T){
  const U=[...new Set(T.flatMap(ch))].sort(order);
  const mvec=t=>{const M=counts(ch(t));return U.map(u=>M.get(u)||0)};
  const L=new Map();
  for(const t of T)box(mvec(t),k=>L.set(k.join(','),k));
  const grid=[...L.values()].sort((a,b)=>a.reduce((v,k,i)=>v+(k-b[i])*sz(U[i]),0)||a.join(',').localeCompare(b.join(',')));
  const P=closure(U.flatMap(u=>[...leafIE(u).keys()]));
  const {rows,index}=lib(P),ell=U.map(u=>[...leafIE(u)].map(([t,v])=>[index.get(t),new Q(v,sig(u))]));
  const out=new Map();
  for(const k of grid){
    if(k.every(x=>x===0)){out.set(k.join(','),index.get(LEAF));continue}
    const M=new Map();
    for(let u=0;u<U.length;u++)if(k[u])for(const [j,a] of ell[u])M.set(j,(M.get(j)||Z).add(q(k[u]).mul(a)));
    out.set(k.join(','),rows.length);rows.push([...M].filter(([,a])=>a.n!==0n));
  }
  const diff=m=>{
    const w=[];box(m,k=>{
      let a=O;for(let i=0;i<m.length;i++)a=a.mul(new Q((m[i]-k[i])%2?-bin(m[i],k[i]):bin(m[i],k[i]),fac(m[i])));
      w.push([out.get(k.join(',')),a])
    });return w;
  };
  const divs=grid.map(k=>mk(k.flatMap((m,i)=>Array(m).fill(U[i]))));
  ok(new Set(divs).size===grid.length,'divisor grid duplicate');
  ok(rows.length===P.length+grid.length-1,'grid count');
  return {U,P,rows,mvec,diff,grid,divs,out};
}
function shift(rows,rho,gamma){return rows.map((row,i)=>[...row.map(([j,a])=>[j,a.mul(rho)]),[i,gamma]])}
let famCount=0,isolatedCount=0,divPairCount=0,shiftCount=0,compositeCount=0,fullDirectCount=0;
const fullCounts=[];
function checkGrid(T,n,{doShift=false,mod=null}={}){
  const G=gridLib(T),Vs=inputs(n),F=profiles(native(G.rows,R),Vs,R);
  famCount++;
  let active=new Set();
  for(const t of T){
    const w=G.diff(G.mvec(t));for(const [j,a] of w){ok(a.n!==0n,'zero box weight');active.add(j)}
    for(const v of Vs){const x=pair(w,F.get(v),R);ok(x.eq(q(v===t?1:0)),'isolation '+t+' '+v+' '+x);isolatedCount++}
  }
  ok(active.size===G.grid.length,'uncovered active support');
  for(let j=0;j<G.grid.length;j++){
    const w=G.diff(G.grid[j]),t=G.divs[j];
    for(const v of G.divs)if(sz(v)<=sz(t)){
      ok(pair(w,F.get(v),R).eq(q(v===t?1:0)),'divisor rank '+t+' '+v);divPairCount++;
    }
  }
  if(doShift){
    const rho=new Q(3n,5n),gamma=new Q(-2n,3n),Fs=profiles(native(shift(G.rows,rho,gamma),R),Vs,R);
    for(const t of T){const w=G.diff(G.mvec(t)).map(([j,a])=>[j,a.div(rho.pow(n-1))]);
      for(const v of Vs){ok(pair(w,Fs.get(v),R).eq(q(v===t?1:0)),'shift '+t+' '+v);shiftCount++}
    }
  }
  if(mod!==null){
    const ops=MOD(mod),Fm=profiles(native(G.rows,ops),Vs,ops);
    for(const t of T){const w=wnative(G.diff(G.mvec(t)),ops);
      for(const v of Vs){ok(ops.eq(pair(w,Fm.get(v),ops),v===t?ops.o:ops.z),'composite '+t+' '+v);compositeCount++}
    }
  }
  return G;
}
for(let n=3;n<=8;n++){
  const T=grades[n].filter(t=>t!==tall(n));
  const full=checkGrid(T,n,{doShift:n<=7,mod:[0,0,0,25,35,49,49,121,121][n]});
  ok(full.grid.length===through(n).length-1,'full support count');
  fullCounts.push([n,T.length,full.grid.length,full.P.length,full.rows.length]);
  for(const t of T){
    const G=checkGrid([t],n,{doShift:sz(t)<=5});
    let exact=1;for(const m of counts(ch(t)).values())exact*=m+1;
    ok(G.grid.length===exact,'single support formula');
  }
  const candidates=[T.filter((_,i)=>i%2===0),T.filter(t=>ch(t).length>=2),T.filter(t=>ch(t).length===1),T.filter(t=>ch(t).includes(LEAF))];
  for(const S of candidates)if(S.length&&S.length!==T.length)checkGrid(S,n,{doShift:n<=5});
  // The full direct nonchain library has no inactive stages.
  const P=through(n).filter(t=>t!==tall(n)),{rows,index}=lib(P),Vs=inputs(n),F=profiles(native(rows,R),Vs,R);
  const active=new Set();
  for(const t of T){
    const w=[...leafIE(t)].map(([s,a])=>[index.get(s),new Q(a,sig(t))]);
    for(const [j,a] of w){ok(a.n!==0n,'pruning coefficient');active.add(j)}
    for(const v of Vs){ok(pair(w,F.get(v),R).eq(q(v===t?1:0)),'direct correction '+t+' '+v);fullDirectCount++}
  }
  ok(active.size===P.length,'direct support');
}
function solve(M,b){
  const n=M.length,A=M.map((row,i)=>[...row,b[i]]);
  for(let j=0;j<n;j++){
    let i=j;while(i<n&&A[i][j].n===0n)i++;ok(i<n,'singular dual');
    [A[i],A[j]]=[A[j],A[i]];
    const d=A[j][j];for(let k=j;k<=n;k++)A[j][k]=A[j][k].div(d);
    for(let i=0;i<n;i++)if(i!==j){const e=A[i][j];if(e.n!==0n)for(let k=j;k<=n;k++)A[i][k]=A[i][k].sub(e.mul(A[j][k]))}
  }
  return A.map(row=>row[n]);
}
const dualMem=new Map();
function fullDual(n){
  if(dualMem.has(n))return dualMem.get(n);
  const P=through(n-1),{rows}=lib(P),F=profiles(rows,P,R),M=P.map(t=>F.get(t));
  const dual=P.map((_,i)=>solve(M,P.map((_,j)=>q(i===j?1:0))));
  for(let i=0;i<P.length;i++)for(let k=0;k<P.length;k++)ok(pair(dual[i].map((a,j)=>[j,a]),F.get(P[k]),R).eq(q(i===k?1:0)),'full dual');
  const res={P,rows,dual};dualMem.set(n,res);return res;
}
function realizeAtoms(n,X,w,ops,E){
  const {P,rows,dual}=fullDual(n);
  const A=native(rows,ops);
  for(const atom of X){
    const row=[];
    for(let j=0;j<P.length;j++){
      let a=ops.z;
      for(let i=0;i<P.length;i++)a=ops.add(a,ops.mul(atom.get(P[i])||ops.z,ops.fromQ(dual[i][j])));
      if(!ops.is0(a))row.push([j,a]);
    }
    A.push(row);
  }
  const Vs=inputs(n),F=profiles(A,Vs,ops),W=w.map((a,i)=>[P.length+i,ops.fromQ(a)]);
  for(const t of Vs)ok(ops.eq(pair(W,F.get(t),ops),ops.fromQ(E.get(t)||Z)),'adaptive target '+n+' '+t);
  return Vs.length;
}
let adaptive4=0,adaptive5=0;
const a2=tall(2),b3=mk([LEAF,LEAF]),bush=n=>mk(Array(n-1).fill(LEAF));
for(const raw of [[2,3,-1],[-5,2,7],[1,0,0],[3,-2,5],[7,-9,11]]){
  const [a,b,c]=raw.map(q),E=new Map([[bush(4),a],[mk([LEAF,a2]),b],[mk([b3]),c]]);
  const X=[],w=[];
  for(let i=0;i<4;i++){
    const x=q(i);X.push(new Map([[LEAF,x],[a2,b.div(a).mul(x.pow(2))],[b3,c.div(a).mul(x.pow(3))]]));
    w.push(a.mul(new Q((3-i)%2?-bin(3,i):bin(3,i),6n)));
  }
  adaptive4+=realizeAtoms(4,X,w,R,E);
}
const adaptive5Witnesses=[];
for(const raw of [[2,1,3],[-2,1,-3],[2,3,1],[-2,3,-1],[5,7,11],[-7,2,-5]]){
  const [a,b,c]=raw.map(q),det=a.mul(c).sub(b.mul(b));ok(det.n!==0n&&a.n!==0n,'generic guard');
  const beta=det.n<0n?a:a.div(q(-2));
  const x=Array.from({length:6},(_,i)=>q(i));
  const w=x.map((v,i)=>{
    let d=1n;for(let j=0;j<6;j++)if(i!==j)d*=BigInt(i-j);
    return a.mul(v).add(beta).div(q(d));
  });
  const P=w.filter(v=>v.n>0n).length;
  ok(P===(det.n<0n?3:(a.n>0n?4:2))&&w.every(v=>v.n!==0n),'weight inertia');
  const mom=k=>w.reduce((s,v,i)=>s.add(v.mul(x[i].pow(k))),Z);
  for(let k=0;k<4;k++)ok(mom(k).eq(Z),'Lagrange zero moment');ok(mom(4).eq(a),'Lagrange fourth');
  const mu=[-1,3,-3,1,0,0].map(q),v=mu.map((u,i)=>u.div(w[i]));
  for(let k=0;k<3;k++)ok(w.reduce((s,z,i)=>s.add(z.mul(v[i]).mul(x[i].pow(k))),Z).eq(Z),'orthogonal vector');
  const qv=w.reduce((s,z,i)=>s.add(z.mul(v[i].pow(2))),Z),D=c.sub(b.pow(2).div(a)).div(qv);
  ok(D.n>0n,'wrong radical sign');
  const ops=QUAD(D);
  const E=new Map([[bush(5),a],[mk([LEAF,LEAF,a2]),b],[mk([a2,a2]),c]]);
  for(const u of grades[3])E.set(mk([LEAF,u]),q(2+E.size));
  for(const u of grades[4])if(u!==tall(4))E.set(mk([u]),q(-3-E.size));
  ok(E.size===8,'all nonlinear grade5 targets');
  const X=x.map((z,i)=>{
    const atom=new Map([[LEAF,ops.fromQ(z)],[a2,[b.div(a).mul(z.pow(2)),v[i]]]]);
    for(const u of grades[3])atom.set(u,ops.fromQ(E.get(mk([LEAF,u])).div(a).mul(z.pow(3))));
    for(const u of grades[4])atom.set(u,ops.fromQ((E.get(mk([u]))||Z).div(a).mul(z.pow(4))));
    return atom;
  });
  adaptive5+=realizeAtoms(5,X,w,ops,E);
  adaptive5Witnesses.push({abc:raw,positiveWeights:P,radicand:D.toString()});
}
function rankMod(A,ops){
  A=A.map(row=>row.slice());let r=0;
  for(let j=0;j<A[0].length&&r<A.length;j++){
    let i=r;while(i<A.length&&ops.is0(A[i][j]))i++;if(i===A.length)continue;
    [A[i],A[r]]=[A[r],A[i]];const d=ops.inv(A[r][j]);
    for(let k=j;k<A[r].length;k++)A[r][k]=ops.mul(A[r][k],d);
    for(let i=r+1;i<A.length;i++){const e=A[i][j];if(e!==0n)for(let k=j;k<A[i].length;k++)A[i][k]=ops.sub(A[i][k],ops.mul(e,A[r][k]))}
    r++;
  }
  return r;
}
const rr=MOD(65537n),generic=[];
for(let n=3;n<=10;n++){
  let witness;
  for(let seed=1;seed<=16&&!witness;seed++){
    let state=BigInt(seed+113*n),E=new Map();
    for(const t of grades[n]){state=(1664525n*state+1013904223n)%4294967296n;E.set(t,t===tall(n)?0n:state%rr.p)}
    const ranks=[];
    for(let d=0;d<n;d++){
      const A=grades[d+1].map(v=>grades[n-d].map(u=>E.get(rootSum(v,u))));
      ranks.push(rankMod(A,rr));
    }
    if(ranks.every((r,d)=>r===Math.min(grades[d+1].length,grades[n-d].length)))witness={n,seed,ranks,sum:ranks.reduce((a,b)=>a+b,0)};
  }
  ok(witness,'generic rank witness '+n);generic.push(witness);
}
const receipt={status:'PASS',leafIE:{trees:through(8).length,edgeMasks,nonzeroTerms:leafTerms},families:famCount,
  rawCorrectionCoordinates:isolatedCount,divisorRankTriangleCoordinates:divPairCount,shiftCoordinates:shiftCount,
  compositeCoordinates:compositeCount,directFullCoordinates:fullDirectCount,
  fullCountsColumns:['grade','nonchainTargets','fixedSupport','gridPredecessors','gridTotalStages'],fullCounts,
  adaptive4Coordinates:adaptive4,adaptive5Coordinates:adaptive5,adaptive5Witnesses,
  genericRankPrime:rr.p.toString(),generic};
console.log(JSON.stringify(receipt,null,2));
