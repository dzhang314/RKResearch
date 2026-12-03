const fs = require("node:fs");
const vm = require("node:vm");
const expected = JSON.parse(fs.readFileSync(process.argv[4], "utf8"));
const readDefinitions = (path, sentinel) => {
  const source = fs.readFileSync(path, "utf8");
  const end = source.indexOf(sentinel);
  if (end < 0) throw Error("expected to find marker " + sentinel);
  return source.slice(0, end);
};
const gatesSource = readDefinitions(process.argv[3], "const p=29");
const literalSource = readDefinitions(process.argv[2], 'if(process.argv.includes("--scan"))');
const F = vm.runInNewContext(gatesSource + "\narithmetic(37)");
const Q = vm.runInNewContext(gatesSource + "\narithmetic(1369)");
const { t, r, x } = expected;
const evaluate = ([tau, s, x, z1, v, w]) => Q.core(tau, s, t, r, x, z1, v, w);
const f = evaluate(x);
if (f.some(v => v % 37)) throw Error("nonzero gate at the residue root");
const cols = x.map((_, k) => evaluate(x.map((v, i) => v + (i === k ? 37 : 0)))
  .map((v, i) => F.mod((v - f[i]) / 37)));
const M = x.map((_, i) => cols.map(c => c[i]));
const correction = F.solve(M, f.map(v => -v / 37));
const lift = x.map((v, i) => v + 37 * correction[i]);
if (evaluate(lift).some(Boolean)) throw Error("nonzero gate at the first lift");
for (const [key, got] of Object.entries({ f, M, correction, lift })) {
  if (JSON.stringify(got) !== JSON.stringify(expected[key])) throw Error("unexpected " + key);
}

// Laplace expansion suffices for the six-by-six Jacobian.
function determinant(matrix) {
  if (matrix.length === 0) return 1;
  return F.mod(matrix[0].reduce((acc, coefficient, column) => {
    const minor = matrix.slice(1).map(row => row.filter((_, j) => j !== column));
    return acc + (column % 2 ? -1 : 1) * coefficient * determinant(minor);
  }, 0));
}
const det = determinant(M);
if (det !== 12) throw Error("unexpected Jacobian determinant");
const build = vm.runInNewContext(literalSource + `
(p, t, r, [tau,s,x,z1,v,w]) => literal(p, arithmetic(p).core(tau,s,t,r,x,z1,v,w))
`);
for (const [witness, root] of [[expected.rep[0], x], [expected.rep[1], lift]]) {
  const actual = build(witness.p, t, r, root);
  if (JSON.stringify(actual) !== JSON.stringify(witness.tableau))
    throw Error("literal tableau mismatch at modulus " + witness.p);
}
console.log(JSON.stringify({ det, correction, lift }));
