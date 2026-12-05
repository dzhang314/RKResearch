// Node.js exact replay. Run with --tableau to emit sparse rows and weights.
const tableau = (() => {
  function gcd(a, b) {
    if (a < 0n) a = -a;
    if (b < 0n) b = -b;
    while (b) [a, b] = [b, a % b];
    return a;
  }
  function rat(a, b = 1n) {
    if (!b) throw Error("zero denominator");
    if (b < 0n) [a, b] = [-a, -b];
    const g = gcd(a, b);
    return [a / g, b / g];
  }
  const z = rat(0n), one = rat(1n);
  const add = (x, y) => rat(x[0] * y[1] + y[0] * x[1], x[1] * y[1]);
  const neg = x => [-x[0], x[1]];
  const sub = (x, y) => add(x, neg(y));
  const mul = (x, y) => rat(x[0] * y[0], x[1] * y[1]);
  const div = (x, y) => rat(x[0] * y[1], x[1] * y[0]);
  const assert = (check, name) => { if (!check) throw Error(name); };
  const facts = [1n];
  for (let i = 1; i <= 9; i++) facts.push(BigInt(i) * facts[i - 1]);
  function denominator(diagonal) {
    const q = [one];
    for (const a of diagonal) {
      q.push(z);
      for (let j = q.length - 1; j > 0; j--) q[j] = sub(q[j], mul(a, q[j - 1]));
    }
    return q;
  }
  const coefficient = (q, n) => q.slice(0, n + 1).reduce(
    (v, a, j) => add(v, mul(a, rat(1n, facts[n - j]))), z);
  function squaredModulusCoefficient(q, n) {
    return q.reduce((v, a, j) => {
      const b = q[2 * n - j];
      return b ? add(v, mul((j + n) % 2 ? neg(a) : a, b)) : v;
    }, z);
  }
  const diagonal = [269n, 232n, 222n, 264n, 205n, 198n, 236n].map(a => rat(a, 1000n));
  const first = denominator(diagonal);
  diagonal.push(div(coefficient(first, 8), coefficient(first, 7)));
  assert(diagonal.every(a => a[0] > 0n), "nonpositive diagonal");
  const Q = denominator(diagonal);
  const P = Array.from({length: 8}, (_, i) => coefficient(Q, i));
  assert(coefficient(Q, 8)[0] === 0n, "linear order eight");
  const defect = neg(coefficient(Q, 9));
  assert(defect[0] !== 0n, "linear order nine");
  const margin = Array.from({length: 9}, (_, i) => sub(
    squaredModulusCoefficient(Q, i), squaredModulusCoefficient(P, i)));
  assert(margin.every((a, i) => i <= 4 ? a[0] === 0n : a[0] > 0n), "imaginary-axis test");
  // Residues of (P-Q)/(z Q) at the eight distinct inverse diagonals.
  const weights = diagonal.map((a, i) => {
    let v = z;
    for (let j = 7; j >= 0; j--) v = add(P[j], div(v, a));
    const other = diagonal.reduce((w, b, j) => j === i ? w : mul(w, sub(one, div(b, a))), one);
    assert(other[0] !== 0n, "duplicate diagonal");
    return div(mul(a, v), other);
  });
  function treesThrough(order) {
    const all = [{id:0, size:1, height:0, children:[], factorial:1n}];
    for (let size = 2; size <= order; size++) {
      const layer = [];
      function addForest(remaining, first, children) {
        if (!remaining) {
          layer.push({
            id: all.length + layer.length, size, children,
            height: 1 + Math.max(...children.map(t => t.height)),
            factorial: children.reduce((f, t) => f * t.factorial, BigInt(size))
          });
          return;
        }
        for (let j = first; j < all.length && all[j].size <= remaining; j++)
          addForest(remaining - all[j].size, j, [...children, all[j]]);
      }
      addForest(size - 1, 0, []);
      all.push(...layer);
    }
    return all;
  }
  const trees = treesThrough(8);
  const stock = trees.filter(t => t.height <= 6);
  const reads = [];
  for (const u of stock) {
    const phi = [], applied = [];
    for (const t of trees) {
      phi[t.id] = t.children.reduce((a, child) => a * applied[child.id], 1n);
      applied[t.id] = u.children.reduce((a, child) => a + reads[child.id][t.id], 0n);
    }
    reads[u.id] = phi;
  }
  const scalar = [z];
  let powers = diagonal.map(() => one);
  for (let k = 1; k <= 9; k++) {
    scalar[k] = weights.reduce((s, v, i) => add(s, mul(v, powers[i])), z);
    const expected = add(rat(1n, facts[k]), k === 9 ? defect : z);
    assert(sub(scalar[k], expected)[0] === 0n, "bad residue expansion");
    powers = powers.map((v, i) => mul(v, diagonal[i]));
  }
  const matrix = stock.map(t => stock.map(u => rat(reads[u.id][t.id])));
  const correction = stock.map(t => sub(rat(1n, t.factorial), scalar[t.size]));
  // Exact elimination. Recheck every tree using the original stock afterward.
  for (let j = 0; j < stock.length; j++) {
    let k = j;
    while (k < stock.length && !matrix[k][j][0]) k++;
    assert(k < stock.length, "singular correction stock");
    [matrix[k], matrix[j]] = [matrix[j], matrix[k]];
    [correction[k], correction[j]] = [correction[j], correction[k]];
    const pivot = matrix[j][j];
    for (let l = j; l < stock.length; l++) if (matrix[j][l][0]) matrix[j][l] = div(matrix[j][l], pivot);
    correction[j] = div(correction[j], pivot);
    for (let i = j + 1; i < stock.length; i++) {
      const factor = matrix[i][j];
      if (!factor[0]) continue;
      for (let l = j; l < stock.length; l++) if (matrix[j][l][0]) matrix[i][l] = sub(matrix[i][l], mul(factor, matrix[j][l]));
      correction[i] = sub(correction[i], mul(factor, correction[j]));
    }
  }
  for (let j = stock.length - 1; j >= 0; j--)
    for (let k = j + 1; k < stock.length; k++)
      if (matrix[j][k][0]) correction[j] = sub(correction[j], mul(matrix[j][k], correction[k]));
  for (const t of trees) {
    const actual = stock.reduce((s, u, j) => add(s, mul(correction[j], rat(reads[u.id][t.id]))), scalar[t.size]);
    assert(sub(actual, rat(1n, t.factorial))[0] === 0n, "failed rooted-tree condition");
  }
  assert(trees.length === 200 && stock.length === 199, "tree census");
  const rows = diagonal.map((a, i) => [[i + 1, a]]);
  const stages = new Map(stock.map((u, j) => [u.id, j + 1 + diagonal.length]));
  for (const u of stock) {
    const multiplicities = new Map();
    for (const child of u.children) {
      const i = stages.get(child.id);
      multiplicities.set(i, (multiplicities.get(i) ?? 0n) + 1n);
    }
    rows.push([...multiplicities].map(([i, a]) => [i, rat(a)]));
  }
  return { implicit: 8, explicit: 199, total: 207, layersAtMost: 7, treeChecks: 200,
    diagonal, margin, defect, rows, weights: [...weights, ...correction] };
})();
const {rows, weights, ...summary} = tableau;
const emit = typeof process !== "undefined" && process.argv.includes("--tableau");
console.log(JSON.stringify(emit ? tableau : summary, (_, x) => typeof x === "bigint" ? String(x) : x, 2));
