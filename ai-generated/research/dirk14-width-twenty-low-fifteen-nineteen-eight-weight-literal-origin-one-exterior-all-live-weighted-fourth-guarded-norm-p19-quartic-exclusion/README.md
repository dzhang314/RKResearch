# No quartic parameter residue at 19 in the earlier-ghost weighted-fourth chart

**Theorem.** In the normalized real width-twenty DIRK14 seven-pair chart
with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), eight ordinary nonzero
weights, a literal weighted origin, one ordinarily weighted exterior
singleton, noninvariant pure mask, and an all-live first three proper
prefix, suppose the first physically weighted nonorigin raw is the
fourth proper debut and all five exterior ghosts precede the third
proper raw. Then no place above 19 has parameter residue of degree four.
Together with the earlier place exclusions, the parameter cannot have
rational degree at most four in this particular chart. No unrestricted
stage interval is changed.

## Exact arithmetic and implication

The [fixed guarded-norm reconstruction](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-reconstruction-receipt/README.md)
gives the nonzero necessary reduced parameter polynomial
\(\overline{\mathcal N}\in\mathbb F_{19}[T]\), of measured modular degree
6720. The original polynomial is integral at 19 and vanishes on the
actual chart parameter. The earlier projective theorem excludes a
parameter pole at any place above 19, so an actual \(\bar\theta\)
must be a root of this very reduction. No claim on higher characteristic-zero
coefficients or new place is made.

Put \(g_m=\gcd(\overline{\mathcal N},T^{19^m}-T)\), taken monic.
The polynomial \(T^{19^m}-T\) is square-free and its irreducible factors
have degrees precisely the divisors of \(m\). Thus the exact monic quotient
\(g_4/g_2\) consists of the distinct degree-four factors of
\(\overline{\mathcal N}\); it removes degrees one and two and retains
every degree-four factor. The frozen filter computes it using four
successive modular Frobenius powers. The verified output is the unit
polynomial **1**. It gives no degree-four parameter residue even if the
full residue field is larger. There was no factorization or root scan.

If \([\mathbb Q(\theta):\mathbb Q]\le4\), at a place over 19 the
degree of the residue of \(\theta\) is at most the local residue-field
degree, hence at most four. The earlier [prime, quadratic and cubic
ingress](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-complete/README.md)
rules out smaller residue degrees in this chart, giving the asserted
rational-degree consequence. Other physical charts and arbitrary
higher-degree parameters remain outside this conclusion.

## Exact replay

The literal input reconstruction stdout is pinned by both its
manifest and its SHA-256. The only numeric action of this replay is
the frozen degree-four gcd filter, hard-capped at 60 seconds; stderr
must be empty and the full stdout must match the literal receipt.
The observed arithmetic time was 0.134 seconds.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh
~~~
