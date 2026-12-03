
"use strict";
function generateTrees(maxOrder) {
  const trees = [];
  for (let size = 1; size <= maxOrder; size++) {
    const end = trees.length;
    function visit(remaining, first, children) {
      if (remaining === 0) {
        const density = children.reduce((product, child) => product * trees[child].density, size);
        trees.push({ size, children, density });
        return;
      }
      for (let child = first; child < end && trees[child].size <= remaining; child++) {
        visit(remaining - trees[child].size, child, [...children, child]);
      }
    }
    visit(size - 1, 0, []);
  }
  for (let size = maxOrder + 1; size <= 11; size++) {
    const child = trees.findIndex(tree => tree.size === size - 1 && tree.density === factorial(size - 1));
    trees.push({ size, children: [child], density: factorial(size) });
  }
  return trees;
}
function factorial(n) {
  let value = 1;
  for (let j = 2; j <= n; j++) value *= j;
  return value;
}
function binomial(n, j) {
  return factorial(n) / factorial(j) / factorial(n - j);
}
function replay(modulus) {
  const mod = value => (value % modulus + modulus) % modulus;
  function inverse(value) {
    let remainder = value, nextRemainder = modulus;
    let factor = 1, nextFactor = 0;
    while (nextRemainder) {
      const quotient = Math.floor(remainder / nextRemainder);
      [remainder, nextRemainder] = [nextRemainder, remainder - quotient * nextRemainder];
      [factor, nextFactor] = [nextFactor, factor - quotient * nextFactor];
    }
    if (remainder !== 1) throw Error("nonunit");
    return mod(factor);
  }
  const trees = generateTrees(9);
  if (trees.length !== 488) throw Error("unexpected tree set");
  const gamma = mod(10 * inverse(83)), r = inverse(gamma), n = trees.length;
  const exponential = [1], denominator = [], numerator = [], rationalSeries = [];
  for (let k = 0; k <= 11; k++) {
    if (k) exponential.push(mod(exponential[k - 1] * r * inverse(k)));
    denominator.push(mod((-1) ** k * binomial(11, k)));
    const fixed = denominator.reduce((sum, value, j) => mod(sum + value * exponential[k - j]), 0);
    numerator.push(k <= 9 ? fixed : k === 10 ? 3 : 0);
    rationalSeries.push(denominator.slice(1).reduce(
      (value, coefficient, j) => mod(value - coefficient * rationalSeries[k - j - 1]), numerator[k]));
  }
  const phi = [], advanced = [];
  for (const { children } of trees) {
    const row = trees.map((_, i) => children.reduce((value, child) => mod(value * advanced[child][i]), 1));
    phi.push(row);
    advanced.push(trees.map((stage, i) => mod(stage.children.reduce(
      (value, child) => value + row[child], gamma * row[i]))));
  }
  const target = trees.map(({ size, density }) => {
    if (size <= 9) return inverse(density % modulus);
    let factor = 1;
    for (let j = 0; j < size; j++) factor = mod(factor * gamma);
    return mod(rationalSeries[size] * factor);
  });
  const work = phi.map((row, i) => Int32Array.from([...row, target[i]]));
  for (let j = 0; j < n; j++) {
    const k = work.findIndex((row, i) => i >= j && row[j]);
    if (k < 0) throw Error("singular tableau");
    [work[k], work[j]] = [work[j], work[k]];
    const row = work[j], scale = inverse(row[j]);
    for (let h = j; h <= n; h++) row[h] = mod(row[h] * scale);
    for (let i = j + 1; i < n; i++) {
      const other = work[i], factor = other[j];
      if (factor) for (let h = j; h <= n; h++) other[h] = mod(other[h] - factor * row[h]);
    }
  }
  const b = Array(n).fill(0);
  for (let j = n - 1; j >= 0; j--) {
    const row = work[j];
    let value = row[n];
    for (let i = j + 1; i < n; i++) value = mod(value - row[i] * b[i]);
    b[j] = value;
  }
  const dot = (x, y) => mod(x.reduce((value, entry, i) => value + entry * y[i], 0));
  phi.forEach((row, i) => {
    if (dot(row, b) !== target[i]) throw Error("incorrect elementary weight");
  });
  let v = Array(n).fill(1), measured = [...denominator];
  for (let k = 1; k <= 11; k++) {
    const term = mod(r * dot(b, v));
    for (let j = 0; j <= 11 - k; j++) {
      measured[j + k] = mod(measured[j + k] + term * (-1) ** j * binomial(11 - k, j));
    }
    v = trees.map(stage => mod(r * stage.children.reduce((sum, child) => sum + v[child], 0)));
  }
  if (v.some(Boolean) || String(measured) !== String(numerator)) throw Error("stability numerator mismatch");
  const defect = mod(target[486] - inverse(factorial(10) % modulus));
  if (!defect) throw Error("order-ten chain unexpectedly matches");
  return { modulus, stages: n, orderConditions: 486, orderTenChainDefect: defect, stabilityNumerator: measured };
}
for (const modulus of [1009, 1013]) console.log(JSON.stringify(replay(modulus)));
