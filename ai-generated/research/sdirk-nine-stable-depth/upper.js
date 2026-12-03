
"use strict";
function factorial(n) {
  let value = 1n;
  for (let j = 2; j <= n; j++) value *= BigInt(j);
  return value;
}
function binomial(n, k) {
  return factorial(n) / (factorial(k) * factorial(n - k));
}
const m = 11, scale = 10n ** 10n * factorial(10);
function taylorNumerator(k) {
  let sum = 0n;
  for (let j = 0; j <= k; j++) {
    const sign = (k - j) % 2 ? -1n : 1n;
    sum += sign * binomial(m, k - j) * 83n ** BigInt(j) * (scale / (10n ** BigInt(j) * factorial(j)));
  }
  return sum;
}
const numerator = [...Array.from({ length: 10 }, (_, k) => taylorNumerator(k)), 3n * scale];
const norm = scale * scale;
const H = Array.from({ length: m + 1 }, (_, k) => binomial(m, k) * norm);
for (let i = 0; i < numerator.length; i++) {
  for (let j = 0; j < numerator.length; j++) {
    if ((i + j) % 2) continue;
    const k = (i + j) / 2, sign = (k + j) % 2 ? -1n : 1n;
    H[k] -= sign * numerator[i] * numerator[j];
  }
}
const lower = [31n, 13n, -47n, -10n, 150n, 2n, 1n];
if (H.slice(0, 5).some(Boolean) || lower.some((value, i) => H[5 + i] < value * norm)) {
  throw Error("imaginary-axis positivity bounds failed");
}
if (4n * 31n * 145n <= 52n ** 2n) throw Error("quadratic bound failed");
const orderTenGap = 3n * scale - taylorNumerator(10);
if (orderTenGap <= 15n * scale || orderTenGap >= 16n * scale) throw Error("next chain defect failed");
console.log(JSON.stringify({ numeratorScale: String(scale), numerator: numerator.map(String),
  gapLowerCoefficients: lower.map(Number), orderTenScaledDefectBetween: [15, 16] }));
