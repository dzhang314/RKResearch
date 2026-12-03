const fs = require("node:fs");
const fixtures = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const counts = [1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766];

function check({ p, tableau, chainResidual }) {
  const modulus = BigInt(p);
  const reduce = value => ((value % modulus) + modulus) % modulus;
  const A = tableau.A.map(row => row.map(BigInt));
  const b = tableau.b.map(BigInt);
  if (A.length !== 20 || b.length !== 20 || A.some((row, i) => row.length !== i))
    throw Error("expected 20 strictly triangular rows");
  const one = b.map(() => 1n);
  const dot = (row, vector) => reduce(row.reduce((total, x, i) => total + x * vector[i], 0n));
  const extend = vector => A.map(row => dot(row, vector));
  const trees = [];
  let forests = Array.from({ length: 12 }, () => []);
  forests[0].push({ value: one, density: 1n });
  for (let n = 1; n <= 12; n++) {
    const level = forests[n - 1];
    if (level.length !== counts[n - 1]) throw Error("wrong tree count at order " + n);
    for (const tree of level) {
      const density = reduce(BigInt(n) * tree.density);
      if (reduce(density * dot(b, tree.value)) !== 1n) throw Error("order condition " + n);
      trees.push({ n, density, branch: extend(tree.value) });
    }
    const branches = trees.slice(-level.length);
    // Process one branch type at a time. Increasing weights allow repeated copies.
    for (const branch of branches) {
      for (let weight = n; weight < 12; weight++) {
        for (const forest of forests[weight - n]) {
          forests[weight].push({
            density: reduce(forest.density * branch.density),
            value: forest.value.map((v, i) => reduce(v * branch.branch[i])),
          });
        }
      }
    }
  }
  let chain = one;
  let factorial = 1n;
  for (let n = 2; n <= 13; n++) {
    chain = extend(chain);
    factorial = reduce(factorial * BigInt(n));
  }
  const defect = reduce(factorial * dot(b, chain) - 1n);
  if (defect !== BigInt(chainResidual) || defect % 37n === 0n)
    throw Error("order-13 defect must be a unit");
  return { modulus: p, checks: trees.length, defect: Number(defect) };
}

const [base, lift] = fixtures.rep;
if (base.p !== 37 || lift.p !== 37 ** 2) throw Error("wrong moduli");
const normalized = ({ A, b }) => JSON.stringify({ A, b });
if (normalized(base.tableau) !== normalized({
  A: lift.tableau.A.map(row => row.map(x => x % 37)),
  b: lift.tableau.b.map(x => x % 37),
})) throw Error("lift does not reduce to the base tableau");
for (const witness of fixtures.rep) console.log(JSON.stringify(check(witness)));
