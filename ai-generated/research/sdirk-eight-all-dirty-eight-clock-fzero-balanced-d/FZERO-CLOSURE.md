# All-dirty, eight-clock strict SDIRK8: the entire F=0 chart is excluded

**Scope:** strict ten-stage SDIRK over an arbitrary characteristic-zero field, ordinary order at least eight, all ten physical quadratic defects nonzero, exactly eight distinct abscissae, and zero \(g^2\) coefficient \(F\) in the companion equation \(V=L_3-g(D_3+Fg)\) of the [eight-clock complete intersection](../sdirk-eight-all-dirty-eight-clock-rank/README.md). No coefficient ordering or positivity is used.

There are two doubled labels (D), both Gaussian when \(F=0\), and six singleton labels (S). Each actual three-row end prefix has pairwise distinct literal clocks by the [true phase and distinctness proof](../sdirk-eight-all-dirty-eight-clock-fzero-two-d/END-COUNT-LEDGER.md); the number of D in either prefix is at most two.

1. A zero count at either end is excluded by the [all-singleton prefix proof](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md), using the true weighted mirror for the rear.
2. The [opposing two-D proof](../sdirk-eight-all-dirty-eight-clock-fzero-two-d/README.md) excludes count pair \((2,2)\), and the [mixed proof](../sdirk-eight-all-dirty-eight-clock-fzero-mixed/README.md) excludes \((2,1)\) and \((1,2)\) in the applicable orientation.
3. The only remaining count pair is \((1,1)\). If either physical endpoint is D, it is Gaussian; the other endpoint is its centered reflection and also Gaussian. A physical Gaussian label cannot be S, so either both outer endpoints are D or both are S.
4. Both S endpoints are excluded by the [balanced singleton proof](../sdirk-eight-all-dirty-eight-clock-fzero-balanced-s/README.md). Both D endpoints are excluded by the [shared and opposite balanced proof](README.md), with actual two later S at each end and all scale and leading-coefficient branches covered.

Thus \(F\ne0\) is necessary at exactly eight clocks in the all-dirty ten-stage case. This is an exact chart exclusion, not an eight-clock exclusion, a complete Lean theorem, or an increase to the general order-eight stage floor. The other nonzero-\(F\) eight-clock charts and the nine-/ten-clock cases remain separate.
