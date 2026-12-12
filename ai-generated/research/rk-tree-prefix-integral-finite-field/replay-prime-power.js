// Exact tests of the smaller, fixed stage matrix over prime-power rings.
const dot = (a,b) => a.reduce((z,x,i)=>z+x*b[i],0n);
function trial(p, modulus) {
  const trees=[{order:1,children:[],m:[],sigma:1n}];
  const fac=[1n];
  for(let k=1;k<p;k++) fac.push(fac[k-1]*BigInt(k));
  for(let order=2;order<=p;order++) {
    const end=trees.length;
    function gen(left,j,children,m,sigma) {
      if(left===0){ trees.push({order,children,m,sigma});return; }
      for(let u=j;u<end&&trees[u].order<=left;u++) {
        for(let k=1;k*trees[u].order<=left;k++)
          gen(left-k*trees[u].order,u+1,children.concat(Array(k).fill(u)),
              m.concat([[u,k]]),sigma*fac[k]*trees[u].sigma**BigInt(k));
      }
    }
    gen(order-1,0,[],[],1n);
  }
  const keep=trees.flatMap(({sigma},i)=>sigma%modulus===0n?[]:[i]);
  const R=[],raw=[];
  function bin(x,k) {
    let z=1n;
    for(let i=0;i<k;i++) z*=x-BigInt(i);
    if(z%fac[k]!==0n) throw Error("non-integral binomial");
    return z/fac[k];
  }
  for(const s of keep) {
    const d=keep.findIndex(t=>trees[t].order===trees[s].order);
    const target=new Map(trees[s].m.map(([u,k])=>[u,BigInt(k)]));
    const a=Array(d).fill(0n);
    for(let j=d-1;j>=0;j--) {
      const u=keep[j]; a[j]=(target.get(u)??0n)
        -a.slice(j+1).reduce((z,b,i)=>z+b*R[j+1+i][u],0n);
    }
    const old=R.slice(0,d), oldRaw=raw.slice(0,d);
    const y=[], yraw=[], v=[], w=[];
    for(let t=0;t<trees.length;t++) {
      v.push(trees[t].m.reduce((z,[u,k])=>z*bin(y[u],k),1n));
      w.push(trees[t].children.reduce((z,u)=>z*yraw[u],1n));
      y.push(dot(a,old.map(row=>row[t])));
      yraw.push(dot(a,oldRaw.map(row=>row[t])));
    }
    const i=R.length;
    if(keep.slice(i).some((t,j)=>v[t]!==BigInt(j===0))) throw Error("retained evaluation not unitriangular");
    R.push(v); raw.push(w);
  }
  // Form the literal P_t polynomials and compare P_t evaluations with sigma(t) B_t
  // computed by the actual raw tree recursion, including omitted coordinates.
  const id=new Map(trees.map((t,i)=>[t.children.join(","),i]));
  const P=[];
  function addTerm(g,k,v){g.set(k,(g.get(k)??0n)+v)}
  function prod(f,g) {
    const h=new Map();
    for(const [i,a] of f) for(const [j,b] of g) {
      const k=id.get(trees[i].children.concat(trees[j].children).sort((u,v)=>u-v).join(","));
      if(k===undefined) throw Error("tree product escaped cutoff");
      addTerm(h,k,a*b);
    }
    return h;
  }
  for(let t=0;t<trees.length;t++) {
    let f=new Map([[0,1n]]);
    for(const [u,k] of trees[t].m) {
      const h=new Map([...P[u]].map(([v,b])=>[id.get(String(v)),b]));
      if(h.has(undefined)) throw Error("extension escaped cutoff");
      for(let j=0;j<k;j++) {
        h.set(0,-BigInt(j)*trees[u].sigma);
        f=prod(f,h);
      }
    }
    P.push(f);
    if(f.get(t)!==1n||[...f].some(([u,b])=>b!==0n&&u!==t&&trees[u].order>=trees[t].order))
      throw Error("basis not unitriangular");
    for(let i=0;i<R.length;i++) {
      const ev=[...f].reduce((z,[u,b])=>z+b*raw[i][u],0n);
      if(ev!==trees[t].sigma*R[i][t]) throw Error("raw falling-factorial equality failed");
      if(trees[t].sigma%modulus===0n&&ev%modulus!==0n) throw Error("omitted coordinate nonzero");
    }
  }
  return {p,modulus:String(modulus),rawTrees:trees.length,minimalFixedStages:keep.length};
}
for(const m of [2n,4n,8n,9n,25n]) console.log(JSON.stringify(trial(8,m)));
