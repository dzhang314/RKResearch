# Predeclared one-field third-jet test on the zero-scale cubic complement

This is an **unrun selector**. It asks only whether the original third matrix jet has full column rank on the three conjugate affine residues defined by \(g=R^3+36R^2+31R+39\) over \(47\). It does not reconsider the quadratic, scan other geometric factors, or evaluate projective cases. A nonzero maximal minor proves the one stated three-conjugate exclusion; four zero minors give no exclusion and no automatic further jet.

Use the same paid regular real nineteen-stage zero-affine \(F\) chart with exact whole-middle identity, lower coprimality and characteristic-zero guards as the [geometric census](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-zero-scale-geometric-census-first-quadratic-jet/README.md). Here \(t\ne0\) has positive valuation and \(r\) is integral with \(\bar r\) a root of \(g\) at a place over \(47\). All congruences refer to this valued site. This is not an unrestricted stage bound.

## 1. Use the existing exact degree-five cancellation, not an inferred reduced cancellation

The [published six-smooth proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-six-smooth-zero-scale-discs/README.md#1-compute-one-finite-implicit-jet-in-each-exact-centre-field) forms the finite implicit series of the *entire* characteristic-zero degree-five center
\[
 h=38R^5+77R^4+11R^3-10R^2-28R-8
\]
and checks **over its field** that the entrywise terms of orders zero, one and two in the original primitive matrix \(M\) vanish exactly, before the third full-rank test at the rational residues \(19\) and \(36\). In particular those vanishings are identities in \(\mathbb Q[R]/(h)\); they do not depend on those two residue substitutions. The reduction at \(47\) is \(38(R-19)(R-36)g\). The [observed geometric atlas](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-zero-scale-geometric-gcd-h-selector/replay.observed.txt) separately certifies that \(g\) is irreducible, that \(\bar F_r(0,R)\) is nonzero in its residue field, and that it belongs to the correct exact all-entry center support. The selector checks the displayed factor identity, the exact zero-order divisions by \(h\), and the unit derivative in the \(g\) field; it does not re-run the characteristic-zero proof of the lower jet cancellations.

For any actual extension site choose a simple Hensel lift \(b\) of \(h\) in a common valued extension with the actual \(r\). The exact field identities transfer to \(\mathbb Q(b)\) by this embedding, so the first implicit cubic polynomial
\[
                 \sigma(t)=b+d_1t+d_2t^2+d_3t^3
\]
has integral coefficients at that site, determined by the unit \(F_r(0,b)\). Exact divisibility \(F(t,\sigma(t))\in t^4\mathcal O\) and the true unit polynomial divided difference between \(r\) and \(\sigma(t)\) give \(r-\sigma(t)\in t^4\mathcal O\). Thus the original \(M(t,r)/t^3\) is integral and reduces to the third coefficient evaluated in the nominated cubic field. This use of the exact field identities is why no presumed unramified place or approximate zero is used in the lifting argument.

## 2. The one residue test and its bound

The selector reconstructs the same common primitive \(F,M\) from the pinned exact prefix, ending before building any generic maximal minors or resultants. In \(\mathbb F_{47}[R]/g\) it then solves the three affine coefficient equations successively using the same unit derivative: evaluating each affine equation at zero for the new coefficient obtains its known term, not a guessed expansion value. It checks the coefficient equations and all reduced lower matrix rows as diagnostics. It reports the four true third-jet maximal minors in the prescribed order. A nonzero minor forces rank three at every conjugate by Frobenius and in all extending residue fields, contradicting the original exact rank two. This is the only exclusion the selector would prove.

The reused exact matrix prefix is the one already run within the 145-second cap for the six-smooth proof and the geometric census, and all new work is on four-term series in a degree-three field. The driver has the same internal 145-second cap; no new timing measurement, no further jet, and no fallback is asserted at seal time. It verifies the previous observed atlas by hash without repeating that test.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout 145s python -B replay.py [pinned-research-parent-directory]
