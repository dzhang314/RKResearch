const reduce = (value, modulus) => ((value % modulus) + modulus) % modulus;

function cases(p, modulus) {
  const mod = value => reduce(value, modulus);
  function inverse(value) {
    let remainder = mod(value), oldRemainder = modulus;
    let coefficient = 1n, oldCoefficient = 0n;
    while (remainder !== 0n) {
      const q = oldRemainder / remainder;
      [oldRemainder, remainder] = [remainder, oldRemainder - q * remainder];
      [oldCoefficient, coefficient] = [coefficient, oldCoefficient - q * coefficient];
    }
    if (oldRemainder !== 1n) throw Error("nonunit pivot");
    return mod(oldCoefficient);
  }
  const dot = (row, vector) => mod(row.reduce((total, a, i) => total + a * vector[i], 0n));
  const m = (p + 1) / 2;
  const stepCounts = Array.from({ length: m }, (_, i) => BigInt(i + 1));
  const scales = stepCounts.map(n => inverse(n * n));
  const midpointWeights = scales.map((node, i) => scales.reduce((weight, other, j) =>
    i === j ? weight : mod(weight * -other * inverse(node - other)), 1n));
  const allNodes = Array.from({ length: 2 * m }, (_, i) => inverse(2n * BigInt(i + 1)));
  const correction = allNodes.map((node, i) => allNodes.reduce((weight, other, j) =>
    i === j ? weight : mod(weight * inverse(node - other)), 1n));

  const A = [], bEven = [], firstStages = [];
  for (let n = 1; n <= m; n++) {
    firstStages.push(A.length);
    const step = inverse(BigInt(n));
    for (let j = 0; j < n; j++) {
      A.push(Array(firstStages[n - 1]).fill(0n).concat(Array(j).fill(step), [allNodes[n - 1]]));
      bEven.push(mod(midpointWeights[n - 1] * step));
    }
  }
  for (let n = m; n < 2 * m; n++) {
    firstStages.push(A.length);
    A.push(Array(A.length).fill(0n).concat([allNodes[n]]));
    bEven.push(0n);
  }
  const bOdd = bEven.slice();
  firstStages.forEach((i, j) => { bOdd[i] = mod(bOdd[i] + correction[j]); });

  const depth = [];
  A.forEach((row, i) => {
    depth.push(row.slice(0, i).reduce((max, a, j) => a === 0n ? max : Math.max(max, depth[j] + 1), 1));
  });
  if (A.length !== m * (m + 3) / 2 || Math.max(...depth) !== m) throw Error("wrong stage count or depth");
  const one = bEven.map(() => 1n);
  const advance = vector => A.map(row => dot(row, vector));
  const forests = Array.from({ length: p + 1 }, () => []);
  forests[0].push({ weight: one, density: 1n });
  let throughOdd = 0, atEven = 0;
  for (let n = 1; n <= p + 1; n++) {
    const next = forests[n - 1].map(({ weight, density }) => {
      const D = mod(BigInt(n) * density);
      if (mod(D * dot(bEven, weight)) !== 1n) throw Error("even output condition");
      const oddResidual = mod(D * dot(bOdd, weight) - 1n);
      if (oddResidual !== (n <= p ? 0n : D)) throw Error("odd output residual");
      return { branch: advance(weight), density: D };
    });
    if (n <= p) throughOdd += next.length;
    else atEven = next.length;
    for (const tree of next) {
      for (let w = n; w <= p; w++) {
        for (const f of forests[w - n]) {
          forests[w].push({
            weight: f.weight.map((v, i) => mod(v * tree.branch[i])),
            density: mod(f.density * tree.density),
          });
        }
      }
    }
  }

  const c = advance(one);
  const commutator = vector => advance(vector.map((v, i) => mod(v * c[i])))
    .map((v, i) => mod(v - c[i] * advance(vector)[i]));
  const iterate = (count, operator, initial) => {
    let vector = initial;
    for (let i = 0; i < count; i++) vector = operator(vector);
    return vector;
  };
  const d = m - 1;
  const mass = mod(BigInt((-1) ** d) * inverse(Array.from({length:p}, (_, i) => BigInt(i + 1)).reduce((a, b) => mod(a * b), 1n)));
  if (dot(bEven, iterate(d, commutator, one)) !== mass) throw Error("wrong path mass");
  const normalized = mod(mass * inverse(BigInt(p + 1)));
  for (let j = 0; j <= d; j++) {
    const prefix = iterate(j, commutator, one);
    const diag = prefix.map((v, i) => mod(A[i][i] * v));
    const clock = prefix.map((v, i) => mod(c[i] * v));
    if (dot(bEven, iterate(d - j, commutator, diag)) !== normalized ||
        dot(bEven, iterate(d - j, commutator, clock)) !== mod(BigInt(2*j+1) * normalized))
      throw Error("wrong path moment");
  }
  return {
    order: p, modulus: Number(modulus), stages: A.length, layers: Math.max(...depth),
    conditions: throughOdd, nextOrderNonzeroDefects: atEven, evenPathMoments: 2 * m,
  };
}

for (const [order, modulus] of [[3, 25n], [5, 49n], [7, 121n], [9, 121n], [11, 169n]]) {
  console.log(JSON.stringify(cases(order, modulus)));
}
