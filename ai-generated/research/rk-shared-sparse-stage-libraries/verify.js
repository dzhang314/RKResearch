// Exact finite-field replay of shared sparse stage libraries.
// No dependencies; run with node verify.js.
(function(emit) {
"use strict";
const P=101;
const M=x=>((x%P)+P)%P;
function inv(x) {
  if(!x) throw Error("zero inverse");
  let a=x,r=1,e=P-2;
  while(e){if(e&1) r=r*a%P; a=a*a%P;e>>=1;}
  if(M(r*x)!==1) throw Error("bad inverse");
  return r;
}
function check(x,msg) {if(!x) throw Error(msg);}
function trees(maxOrder) {
  const T=[], end=[0];
  function add(ch) {
    let n=1,F=1;
    for(const u of ch){n+=T[u].n;F=F*T[u].fac%P;}
    T.push({ch:ch.slice(),n,fac:n*F%P});
  }
  add([]); end.push(1);
  for(let n=2;n<=maxOrder;n++){
    const old=T.length,ch=[];
    function go(left,lo) {
      if(!left){add(ch);return;}
      for(let i=lo;i<old&&T[i].n<=left;i++) {
        ch.push(i);go(left-T[i].n,i);ch.pop();
      }
    }
    go(n-1,0);end.push(T.length);
  }
  const known=[0,1,2,4,8,17,37,85,200,486,1205,3047,7813];
  for(let n=1;n<=maxOrder;n++)check(end[n]===known[n],"tree list count");
  return {T,end};
}
class Basis {
  constructor(n) {this.n=n;this.at=Array(n);this.rows=[];}
  // Each normalized accepted row has a triangular expression in the actual
  // selected stages. Save the exact elimination coefficients for output solve.
  add(v,id) {
    const n=this.n,x=Uint16Array.from(v.subarray(0,n)),terms=[];
    for(let i=0;i<n;i++) {
      const a=x[i];
      if(a===0) continue;
      const old=this.at[i];
      if(old){
        terms.push([old.j,a]);
        x[i]=0;
        for(let l=i+1;l<n;l++)x[l]=(x[l]+(P-a)*old.x[l])%P;
      }else{
        const scale=inv(a);
        for(let l=i;l<n;l++)x[l]=x[l]*scale%P;
        const row={x,id,terms,scale,j:this.rows.length};
        this.rows.push(row);this.at[i]=row;return true;
      }
    }
    return false;
  }
  solve(v,stageCount) {
    const n=this.n,x=Uint16Array.from(v.subarray(0,n));
    const z=new Uint16Array(this.rows.length),out=new Uint16Array(stageCount);
    for(let i=0;i<n;i++){
      const a=x[i];
      if(!a)continue;
      const old=this.at[i];check(!!old,"target outside span");
      z[old.j]=a;x[i]=0;
      for(let l=i+1;l<n;l++)x[l]=(x[l]+(P-a)*old.x[l])%P;
    }
    for(let j=this.rows.length-1;j>=0;j--){
      const row=this.rows[j],a=z[j]*row.scale%P;
      out[row.id]=M(out[row.id]+a);
      for(const [i,q] of row.terms)z[i]=M(z[i]-a*q);
    }
    return out;
  }
}
function profile(T,n,rows,d,parents,coeff) {
  const v=new Uint16Array(n),ext=new Uint16Array(n);
  for(let t=0;t<n;t++){
    let x=1;
    for(const u of T[t].ch)x=x*ext[u]%P;
    v[t]=x;
    let y=d*x;
    for(let j=0;j<parents.length;j++)y+=coeff[j]*rows[parents[j]].v[t];
    ext[t]=y%P;
  }
  return v;
}
function weighted(rows,b,n) {
  const out=new Uint16Array(n);
  for(let i=0;i<rows.length;i++){
    if(!b[i])continue;
    for(let t=0;t<n;t++)out[t]=(out[t]+b[i]*rows[i].v[t])%P;
  }
  return out;
}
function library(k,p,kind,expected,seed) {
  const {T,end}=trees(p+1),full=T.length;
  let state=seed>>>0;
  function r(n){state^=state<<13;state^=state>>>17;state^=state<<5;return(state>>>0)%n;}
  const gamma=(kind==="fixed")?inv(p):0;
  const rows=[{d:gamma,parents:[],coeff:[],v:profile(T,full,[],gamma,[],[])}];
  const bases=[new Basis(1)],attempts=[],sizes=[1],levels=[0];
  check(bases[0].add(rows[0].v,0),"base");
  for(let g=1;g<p;g++) {
    const n=end[g+1],old=rows.length,B=new Basis(n);
    for(let i=0;i<old;i++)check(B.add(rows[i].v,i),"prefix independent");
    let count=0;
    while(rows.length<expected[g]){
      check(++count<100000,"search exhausted");
      const parents=Array.from({length:k},()=>r(old));
      const coeff=Array.from({length:k},()=>r(g+1)); // interpolation grid
      const d=kind==="varying"?r(g+1):gamma;
      const v=profile(T,n,rows,d,parents,coeff);
      const id=rows.length;
      if(B.add(v,id)){
        rows.push({d,parents,coeff,v:profile(T,full,rows,d,parents,coeff)});
        levels.push(g);
      }
    }
    check(B.rows.length===expected[g],"rank");
    sizes.push(rows.length);attempts.push(count);bases.push(B);
  }
  // Independently recompute all actual stage weights directly from the
  // stored lower triangular matrix entries, one tree at a time.
  const dense=Array.from({length:rows.length},()=>new Uint16Array(full));
  for(let t=0;t<full;t++)for(let i=0;i<rows.length;i++){
    let v=1;
    for(const u of T[t].ch){
      let e=rows[i].d*dense[i][u];
      for(let j=0;j<rows[i].parents.length;j++)e+=rows[i].coeff[j]*dense[rows[i].parents[j]][u];
      v=v*(e%P)%P;
    }
    dense[i][t]=v;
    check(v===rows[i].v[t],"independent tree replay");
  }
  for(let i=0;i<rows.length;i++){
    check(rows[i].parents.every(j=>j<i&&levels[j]<levels[i]),"strict shared causal predecessor");
    check(new Set(rows[i].parents.filter((_,j)=>rows[i].coeff[j])).size<=k,"row cap");
  }
  const n=end[p],B=bases[p-1],res=[],outputs=[];
  function target(q){return Uint16Array.from(T.slice(0,n).map(t=>t.n<=q?inv(t.fac):0));}
  const outP=B.solve(target(p),rows.length);
  for(let q=1;q<=p;q++){
    let b;
    if(q===p)b=outP.slice();
    else if(kind==="fixed"&&q===p-1){
      const old=sizes[p-2],oldB=bases[p-2],j=old;
      check(j<rows.length,"strict top rank gain");
      const coeff=oldB.solve(rows[j].v,rows.length);
      b=outP.slice();
      for(let i=0;i<old;i++)b[i]=M(b[i]-coeff[i]);
      b[j]=M(b[j]+1);
    }else b=B.solve(target(q),rows.length);
    const vals=weighted(rows,b,full);
    for(let t=0;t<end[q];t++)check(vals[t]===inv(T[t].fac),"exact lower tree moment");
    let fails=0;
    for(let t=end[q];t<end[q+1];t++)if(vals[t]!==inv(T[t].fac))fails++;
    check(fails>0,"exact, not just lower order");
    outputs.push(b);
    res.push([q,b.filter(v=>v!==0).length,fails]);
  }
  // Compact reproducibility checksum on selected rows and all output vectors.
  let h=2166136261>>>0;
  function feed(x){h=Math.imul((h^x)>>>0,16777619)>>>0;}
  for(const row of rows){feed(row.d);feed(row.parents.length);for(let j=0;j<row.parents.length;j++){feed(row.parents[j]);feed(row.coeff[j]);}}
  for(const b of outputs)for(const x of b)feed(x);
  emit({kind,k,p,prime:P,ranks:sizes,candidates:attempts,exactOutputs:res,signature:h.toString(16).padStart(8,"0")});
}
const tests=[
 [0,1,"explicit",[1],0x11223344],
 [1,4,"explicit",[1,2,4,8],0x12345678],
 [1,5,"fixed",[1,2,4,8,16],0x13579bdf],
 [1,6,"varying",[1,2,4,8,17,37],0x2468ace1],
 [2,9,"explicit",[1,2,4,8,17,37,85,200,486],0x89abcdef],
 [2,10,"fixed",[1,2,4,8,17,37,85,200,486,1202],0x23456789]
];
for(const t of tests)library(...t);
})(typeof text==="function"?text:x=>console.log(JSON.stringify(x)));
