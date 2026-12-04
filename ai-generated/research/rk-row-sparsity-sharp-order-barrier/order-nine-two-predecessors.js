// Run with Node.js. The stencil rank is selected modulo 1009, then solved and checked over Q.
// The rooted-tree replay evaluates the expanded construction by sharing partial sums.
console.log(JSON.stringify((function () {
function gcd(a,b) {
  if (a < 0n) a = -a;
  if (b < 0n) b = -b;
  while (b) [a,b] = [b,a%b];
  return a;
}
function fraction(n,d=1n) {
  if (!d) throw new Error("zero denominator");
  if (d<0n) [n,d]=[-n,-d];
  const g=gcd(n,d);
  return [n/g,d/g];
}
const add=(a,b)=>fraction(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const sub=(a,b)=>fraction(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>fraction(a[0]*b[1],a[1]*b[0]);
const zero=[0n,1n], one=[1n,1n];

function solve(columns,rhs) {
  const n=rhs.length;
  const a=rhs.map((v,i)=>[...columns.map(c=>fraction(c[i])),v]);
  for (let i=0;i<n;i++) {
    const j=a.findIndex((row,j)=>j>=i && row[i][0]);
    if (j<0) throw new Error("singular interpolation matrix");
    [a[i],a[j]]=[a[j],a[i]];
    const d=a[i][i];
    for (let k=i;k<=n;k++) a[i][k]=div(a[i][k],d);
    for (let j=0;j<n;j++) {
      if (j===i || !a[j][i][0]) continue;
      const c=a[j][i];
      for (let k=i;k<=n;k++) a[j][k]=sub(a[j][k],mul(c,a[i][k]));
    }
  }
  return a.map(row=>row[n]);
}

const prime=1009;
const mod=x=>((x%prime)+prime)%prime;
const reduce=x=>mod(Number(x%BigInt(prime)));
function inv(x) {
  if (!x) throw new Error("zero mod denominator");
  let y=1;
  for (let n=prime-2;n;n>>=1,x=mod(x*x)) if(n&1) y=mod(y*x);
  return y;
}


function partitions(n,min=1) {
  if (!n) return [[]];
  const out=[];
  for (let k=min;k<=n;k++) for (const p of partitions(n-k,k)) out.push([k,...p]);
  return out;
}
const product=xs=>xs.reduce((a,b)=>a*b,1n);
function stencil(grade) {
  const monomials=Array.from({length:grade+1},(_,n)=>partitions(n)).flat();
  const echelon=[], columns=[], samples=[];
  const clocks=[0n,1n,2n,4n,8n,16n,32n,64n];
  const weights=[0n,1n,-1n,2n,-2n,3n,-3n,4n,-4n];
  choose:
  for (let j=0;j<clocks.length;j++) for (let i=0;i<=j;i++) {
    for (const a of weights) for (const b of weights) {
      const x=clocks[i], y=clocks[j];
      const moments=Array.from({length:grade+1},(_,k)=>k?a*x**BigInt(k-1)+b*y**BigInt(k-1):0n);
      const col=monomials.map(m=>product(m.map(k=>moments[k])));
      const v=col.map(reduce);
      for (const [pivot,row] of echelon) {
        const c=v[pivot];
        if (c) for(let k=pivot;k<v.length;k++) v[k]=mod(v[k]-c*row[k]);
      }
      const pivot=v.findIndex(x=>x!==0);
      if (pivot<0) continue;
      const scale=inv(v[pivot]);
      echelon.push([pivot,v.map(x=>mod(x*scale))]);
      columns.push(col);
      samples.push([x,y,a,b]);
      if (columns.length===monomials.length) break choose;
    }
  }
  if (columns.length!==monomials.length) throw new Error("rank "+grade+" "+columns.length);
  const rhs=monomials.map(m=>fraction(1n,product(m.map(BigInt))));
  const coeffs=solve(columns,rhs);
  for (let i=0;i<rhs.length;i++) {
    const got=columns.reduce((v,c,j)=>add(v,mul(fraction(c[i]),coeffs[j])),zero);
    if (got[0]!==rhs[i][0] || got[1]!==rhs[i][1]) throw new Error("rational moment check");
  }
  return {rank:columns.length,rows:samples.map((s,i)=>[...s,coeffs[i]]).filter(s=>s[4][0])};
}

const stencils=Array.from({length:8},(_,i)=>stencil(i+1));

const trees=[[{size:1, children:[], density:1n}]];
const available=[trees[0][0]];
for (let order=2;order<=9;order++) {
  const layer=[];
  function makeChildren(left,start,kids) {
    if (!left) {
      layer.push({size:order,children:kids,density:BigInt(order)*product(kids.map(t=>t.density))});
      return;
    }
    for (let i=start;i<available.length && available[i].size<=left;i++) {
      makeChildren(left-available[i].size,i,[...kids,available[i]]);
    }
  }
  makeChildren(order-1,0,[]);
  trees.push(layer);
  available.push(...layer);
}

const profileMemo=new Map();
function profile(grade,t,kids) {
  if (!kids.length) return one;
  if (!grade || !t) return zero;
  const key=grade+":"+kids.map(k=>k.id).sort((a,b)=>a-b).join(",");
  const weight=kids.reduce((n,k)=>n+k.size,0);
  if (!profileMemo.has(key)) {
    let result=zero;
    for (const [x,y,a,b,coefficient] of stencils[grade-1].rows) {
      let row=zero;
      for (let mask=0;mask<(1<<kids.length);mask++) {
        let powerA=0, powerB=0;
        const left=[],right=[];
        for (let j=0;j<kids.length;j++) {
          if (mask&(1<<j)) {
            powerB++;
            right.push(...kids[j].children);
          } else {
            powerA++;
            left.push(...kids[j].children);
          }
        }
        if ((!a && powerA) || (!b && powerB)) continue;
        const stageValue=mul(profile(grade-1,x,left),profile(grade-1,y,right));
        row=add(row,mul(fraction(a**BigInt(powerA)*b**BigInt(powerB)),stageValue));
      }
      result=add(result,mul(coefficient,row));
    }
    profileMemo.set(key,result);
  }
  return mul(fraction(t**BigInt(weight)),profileMemo.get(key));
}

available.forEach((tree,id)=>{tree.id=id;});
const nodes=Array.from({length:9},(_,i)=>BigInt(i));
const quadrature=solve(nodes.map(x=>nodes.map(k=>x**k)),nodes.map(k=>fraction(1n,k+1n)));
for (const tree of available) {
  const got=nodes.reduce((v,t,i)=>add(v,mul(quadrature[i],profile(8,t,tree.children))),zero);
  if (got[0]!==1n || got[1]!==tree.density) throw new Error("tree "+tree.id);
}
const hilbert3=add(sub(mul(fraction(1n),sub(fraction(1n,15n),fraction(1n,16n))),
                       mul(fraction(1n,2n),sub(fraction(1n,10n),fraction(1n,12n)))),
                   mul(fraction(1n,3n),sub(fraction(1n,8n),fraction(1n,9n))));
if (hilbert3[0]!==1n || hilbert3[1]!==2160n) throw new Error("Hilbert determinant");
return {interpolationRanks:stencils.map(s=>s.rank),nonzeroTerms:stencils.map(s=>s.rows.length),
  counts:trees.map(layer=>layer.length),total:available.length,memo:profileMemo.size,
  determinantRequiredAtOrder10:"1/21600"};

})(), null, 2));
