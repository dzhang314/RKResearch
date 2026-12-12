// Run with node. Builds fixed ERK matrices, checks normal forms on all trees through the stated order, and checks ranks after a common diagonal shift.

function trees(P, cap){
 const t=[{d:1,c:[]}];
 for(let d=2;d<=P;d++){
  const n=t.length;
  function gen(r,j,c){if(!r){t.push({d,c});return;}
   for(let i=j;i<n&&t[i].d<=r;i++)
    for(let m=1;m<=cap&&m*t[i].d<=r;m++)gen(r-m*t[i].d,i+1,c.concat(Array(m).fill(i)));
  } gen(d-1,0,[]);
 }return t;
}
function test(P,q,diag=0) {
 const ext=q===4, mod=x=>(x%q+q)%q, add=(a,b)=>ext?a^b:mod(a+b), neg=a=>ext?a:mod(-a), sub=(a,b)=>add(a,neg(b));
 const mul=(a,b)=>{if(!ext)return mod(a*b);let v=((b&1)?a:0)^((b&2)?a<<1:0);return v&4?v^7:v};
 const inv=a=>{for(let b=1;b<q;b++)if(mul(a,b)===1)return b;return null};
 const ts=trees(P,q===25?P-1:q-1), N=ts.length;
 const dot=(v,w)=>v.reduce((z,c,j)=>add(z,mul(c,w[j])),0);
 function inverse(M){
  let n=M.length;
  let a=M.map((r,i)=>r.concat(Array.from({length:n},(_,j)=>+(i===j))));
  for(let j=0;j<n;j++){
   let k=a.findIndex((r,i)=>i>=j&&inv(r[j])!==null);if(k<0)throw Error("no unit pivot");
   [a[j],a[k]]=[a[k],a[j]];const u=inv(a[j][j]);a[j]=a[j].map(x=>mul(x,u));
   for(let i=0;i<n;i++)if(i!==j){const v=a[i][j];if(v)a[i]=a[i].map((x,l)=>sub(x,mul(v,a[j][l])))}
  }return a.map(r=>r.slice(n));
 }
 // v holds stage evaluations of the ordinary tree basis. change holds the adjusted basis as linear combinations of raw columns.
 const A=[],v=[],change=[], audits=[];
 let nold=0,oldinv;
 for(let d=1;d<=P;d++){
  const n=ts.filter(t=>t.d<=d).length;
  for(let t=nold;t<n;t++){
   let adj=nold?oldinv.map(r=>neg(dot(r,v.map(row=>row[t])))):[];
   change.push(adj.concat(Array(t-nold).fill(0),1));
  }
  // The adjusted grades <= d-1 are independent on the existing rows.
  const B=v.map(row=>change.slice(0,nold).map(c=>dot(c,row)));
  const bi=inverse(B);
  for(let t=nold;t<n;t++){
   let x=Array(nold).fill(0);for(let c of ts[t].c)x[c]++;
   // Choose desired raw unary values from adjusted-variable grid values.
   let y=[];
   for(let k=0;k<nold;k++)y[k]=sub(x[k],dot(change[k].slice(0,k),y));
   let own=ts.slice(0,nold).map(z=>z.c.reduce((r,c)=>mul(r,y[c]),1));
   const rhs=y.map((z,k)=>sub(z,mul(0,own[k])));
   let a=bi.length?[]:[];
   // solve using raw tree inverse, i.e. a*rawMatrix=rhs.
   if(nold)for(let j=0;j<nold;j++)a[j]=dot(rhs,oldinv.map(r=>r[j]));
   const row=Array(N).fill(0);let ay=[];
   for(let k=0;k<N;k++){
    row[k]=ts[k].c.reduce((r,c)=>mul(r,ay[c]),1);
    ay[k]=add(mul(0,row[k]),dot(a,v.slice(0,nold).map(r=>r[k])));
   }
   for(let k=0;k<nold;k++)if(dot(change[k],ay)!==x[k])throw Error("node");
   A.push(a.concat(Array(t-nold).fill(0),0));v.push(row);
  }
  const raw=v.map(row=>row.slice(0,n));
  oldinv=inverse(raw);
  audits.push(n);nold=n;
 }
 // independent direct original tableau replay on every ordinary tree through P
 const check=trees(P,P-1), full=[];
 for(let t of check){
  let f=A.map((r,i)=>t.c.reduce((z,c)=>mul(z,dot(r.map((a,j)=>j===i?add(a,diag):a),full[c].slice(0,i+1))),1));
  full.push(f);
 }
 const idx=new Map(check.map((t,i)=>[t.c.join(","),i]));let red=[], nf=0, large=trees(P,P-1);
 for(let t of check) {
  let c=[];
  for(let i of t.c)c.push(red[i]);
  c.sort((a,b)=>a-b);
  let s=[];
  for(let i=0;i<c.length;){let j=i+1;while(j<c.length&&c[j]===c[i])j++;let m=j-i;if(q!==25)m=1+(m-1)%(q-1);s.push(...Array(m).fill(c[i]));i=j}
  const k=idx.get(s.join(","));
  if(full[red.length].some((h,i)=>h!==full[k][i]))throw Error("normal form");
  red.push(k);
 }
 for(let t=0;t<N;t++){
  const names=[];for(let i=0;i<=t;i++)names.push(idx.get(ts[i].c.map(j=>names[j]).sort((a,b)=>a-b).join(",")));
  const j=names[t];
  if(!diag&&v.some((r,i)=>r[t]!==full[j][i]))throw Error("raw replay");
 }
 inverse(ts.map((_,i)=>ts.map((_,t)=>{
 const names=[];for(let k=0;k<=t;k++)names.push(idx.get(ts[k].c.map(j=>names[j]).sort((a,b)=>a-b).join(",")));
 return full[names[t]][i];
 })));
 return {q,diag,P,dimensions:audits,checks:check.length,finalN:N};
}

for(const [P,q] of [[8,2],[7,3],[7,4],[7,5]]) for(const diag of [0,1]) console.log(JSON.stringify(test(P,q,diag)));
