// Exact arithmetic checks for the four algebraically stable DIRK witnesses.
function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a < 0n ? -a : a;
}
function rat(a, b = 1n) {
  if (b < 0n) [a, b] = [-a, -b];
  const g = gcd(a, b);
  return [a / g, b / g];
}
const r = (a, b = 1) => rat(BigInt(a), BigInt(b));
const z = r(0), one = r(1);
const add = (a,b) => rat(a[0]*b[1]+a[1]*b[0], a[1]*b[1]);
const sub = (a,b) => add(a, [-b[0],b[1]]);
const mul = (a,b) => rat(a[0]*b[0], a[1]*b[1]);
const div = (a,b) => rat(a[0]*b[1], a[1]*b[0]);
const sum = xs => xs.reduce(add,z);
const dot = (xs,ys) => sum(xs.map((x,i) => mul(x,ys[i])));
const assert = (ok, label) => { if (!ok) throw Error(label); };
const eq = (a,b) => sub(a,b)[0] === 0n;
function treesThrough(p) {
  const all = [{id:0,size:1,children:[],factorial:1}];
  for (let size = 2; size <= p; size++) {
    const layer = [];
    function forest(remaining, first, children) {
      if (!remaining) {
        layer.push({id:all.length+layer.length,size,children,
          factorial:children.reduce((v,t) => v*t.factorial,size)});
        return;
      }
      for (let i = first; i < all.length && all[i].size <= remaining; i++)
        forest(remaining-all[i].size,i,[...children,all[i]]);
    }
    forest(size-1,0,[]);
    all.push(...layer);
  }
  return all;
}
const data = [
  {order:1,A:[[one]],b:[one],v:[1],multiplier:one},
  {order:2,A:[[r(1,2)]],b:[one],v:[1],multiplier:z},
  {order:2,A:[[r(1,3),z],[r(1,2),r(1,4)]],b:[r(3,5),r(2,5)],v:[1,-1],multiplier:r(1,25)},
  {order:3,A:[[one,z],[r(-1,3),r(2,3)]],b:[r(1,4),r(3,4)],v:[1,-1],multiplier:r(7,16)},
  {order:4,A:[[one,z,z],[r(-3,4),r(5,4),z],[r(2),r(-3),one]],b:[r(1,6),r(2,3),r(1,6)],v:[1,-2,1],multiplier:r(11,36)}
];
const result = data.map(({order,A,b,v,multiplier}) => {
  assert(b.every(x => x[0]>0n) && multiplier[0]>=0n, "positive algebraic certificate");
  const layers = [];
  const inverseOnes = [];
  for (let i=0; i<A.length; i++) {
    for (let j=0; j<A.length; j++) {
      assert(j<=i || !A[i][j][0], "lower triangularity");
      const Mij = sub(add(mul(b[i],A[i][j]),mul(A[j][i],b[j])),mul(b[i],b[j]));
      assert(eq(Mij,mul(multiplier,r(v[i]*v[j]))), "rank-one Gram identity");
    }
    const earlier = A[i].slice(0,i);
    layers.push(1+Math.max(0,...earlier.map((a,j) => a[0] ? layers[j] : 0)));
    inverseOnes.push(div(sub(one,dot(earlier,inverseOnes)),A[i][i]));
  }
  const applied = [];
  const failures = [];
  let conditions = 0;
  for (const t of treesThrough(order+1)) {
    const phi = b.map((_,i) => t.children.reduce((v,u) => mul(v,applied[u.id][i]),one));
    applied[t.id] = A.map(row => dot(row,phi));
    const residual = sub(dot(b,phi),r(1,t.factorial));
    if (t.size<=order) {
      assert(!residual[0], "ordinary rooted-tree order");
      conditions++;
    } else if (residual[0]) failures.push([t.id,residual]);
  }
  assert(failures.length>0, "exact order");
  return {order, stages:b.length,layers:Math.max(...layers),conditions,
    firstFailedTree:failures[0], MMultiplier:multiplier, stiffLimit:sub(one,dot(b,inverseOnes))};
});
console.log(JSON.stringify(result,(_,x) => typeof x === "bigint" ? String(x) : x));
