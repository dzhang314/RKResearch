# Exact native words for an arbitrary weighted rooted output

There is no ordinary-order hypothesis. For a physical weight row
with `HasBetaOrder m r`, the literal \(bA^k\) has weight shift \(m+k\)
through size \(q\) when \(k+q\le r\). The statement uses the actual
transpose vector in Mathlib and does not relabel stages. Exact
normalized unary trees give the read on each rooted profile;
their differences give the pure-space vanishing at the same cost.

On an actual numerical grade-\(j\) vector \(v\), \(bY^kv\) is
\[
 \bigl((m+1)\cdots(m+k)\bigr)bA^kv,\qquad k+j+1\le r ,
\]
using the actual weighted reverse seeds. In particular, one reflected
clock in a paid path word has exact factor
\[
 bA^kYv=(m+k+1)bA^{k+1}v,\qquad k+j+2\le r .
\]
The theorem is for arbitrary finite coordinate types and uses no
strictness premise. It does not assume reverse ordinary order. The
usual \(k+1\) factor only applies at shift zero.

A separate reusable scalar result derives the ordinary-clock tests
\(\sum_i a_i\beta_m(d_i+j)=0\) from the consecutive weight-shift tests
\(\sum_i a_i\beta_{m+k}(d_i)=0\) for \(k\le j\) and positive integer
tree sizes \(d_i\). It iterates
\(\beta_m(n+1)=\beta_m(n)-(m+1)\beta_{m+1}(n)\).
No extra Vandermonde inversion or numerical arithmetic enters.

These lemmas supply the exact weight factors needed in the independent
[late positive tap](../erk12-weighted-eleven-native-late-tap/README.md)
and later budget-five/clock-delay arguments. On their own they
do not exclude any equality chart.

## Replay

Public import: `RKCert.ReviewedNative.ERKWeightedNativeMidpoint`.
With that OLean root and pinned Mathlib on LEAN_PATH, run:

    lean -j1 -M2200 -o ERK12BetaWeightedWords.olean ERK12BetaWeightedWords.lean

Verified without diagnostics in 7.6 seconds on Lean 4.36.0
(611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The five printed endpoints
use only `propext`, `Classical.choice` and `Quot.sound`.
Source is pinned Mathlib, with no extra arithmetic data or
compiler leaf.
