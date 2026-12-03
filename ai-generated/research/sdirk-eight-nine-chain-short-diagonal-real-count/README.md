# Eighteen distinct positive real roots in the short-diagonal cover

This standalone integer/rational calculation counts the real numbers in the union of the four explicit factors used by the [native nine-edge head-loss cover](../sdirk-eight-nine-chain-short-diagonal-cover-native/README.md). It makes no existence assertion about Runge–Kutta tableaux. Its subdivision does not depend on an approximate root, a CAS root-count routine, field irreducibility, coprimality assertions, or the native proof.

The program reads the four original ascending integer coefficient lists. For every open rational interval \((a,b)\), Descartes' rule bounds the roots in that interval, with multiplicity, by the sign changes of the coefficients of
\[
 (1+X)^d f\!\left(a+(b-a)\frac{X}{1+X}\right).
\]
It recursively partitions \((0,16)\) into dyadic intervals. Every subdivision endpoint is checked to be a nonroot of all four factors. A terminal interval either has zero total variations across the four factors, or has exactly one variation for exactly one factor, whose endpoint signs are opposite. In the latter case it has exactly one root, which is simple. Separate substitutions \(f(-X)\) and \(f(16+X)\) have zero sign changes, and the endpoints \(0,16\) are checked directly.

The exact, disjoint rational isolators are printed in **real-count-exact.txt**. The two cubics each contribute three positive roots; the two degree-twelve factors each contribute six. The separate integral/cofactor comparator of the native packet independently obtains the counts using rational Sturm chains and verifies the six pairwise rational GCDs.

~~~sh
python3 -B isolate.py | cmp - real-count-exact.txt
~~~

This packet uses only the Python standard library. There is no extra Lean real-root-count claim.
