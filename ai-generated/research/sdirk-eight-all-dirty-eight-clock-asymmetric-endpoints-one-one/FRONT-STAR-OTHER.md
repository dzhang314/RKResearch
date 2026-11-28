# Asymmetric endpoints, different visible doubled labels: complete front-star exclusion

**Result (2026-11-28).** Over every characteristic-zero field, a strict ten-stage SDIRK tableau of rooted-tree order eight cannot be all-dirty with exactly eight clock labels if its front endpoint is doubled, its rear endpoint is singleton, each literal end triple sees exactly one doubled label, the visible labels are different, and its front triple is a true star. All three possible reflected phases are excluded. This does not impose oddness, exclude constant \(F\), assume positive weights, or require a fourth physical read. It is not an unrestricted ten-stage exclusion.

The chart ingress and all original polynomial rows are in the companion [rank-loss proof](FRONT-STAR-OTHER-RANK.md), which covers \([U]G=0\). Here \(G=G_0+G_1U\) is its normalized true rear graph condition, and the six affine-in-\(J\) minors are indexed by the three actual rear quartic reads followed by the paid trace. This proof closes \(G_1\ne0\).

## Homogeneous pivot, including saved guards

For \(A(U)=\sum_{i=0}^n A_iU^i\), define
\[
\mathcal H_G(A)=\sum_i A_i(-G_0)^iG_1^{n-i}.
\]
At any actual point with \(G_1\ne0\), this equals \(G_1^nA(U)\). Thus every transformed minor vanishes. Each original true \(U\)-dependent guard transforms to a true nonzero factor, and \(G_1\) itself is a guard only in the regular branch. The replay strips no other factors. Univariate-in-\(h\) guard factors alone are stripped after projecting away \(d\). The rank-loss proof uses the original six minors; it neither divides by \(G_1\) nor inverts a true guard when evaluating the terminal residue fields.

The exposed degrees of the six \(d\)-polynomials are respectively \((11,15,18,18,19,26)\), \((8,18,15,18,16,26)\), and \((8,12,15,8,16,20)\) for reflected A2, A3 and star. The exact guarded gcds in \(h\) have degrees:

| Reflected phase | Degrees of retained irreducibles (with multiplicity) | Total degree |
|---|---|---:|
| A2 | \(1,2,4,12,24,40,9^2\) | 101 |
| A3 | \(1,2,4,12,24,28,9^2\) | 89 |
| star | \(4,9^2,4^4,2^7,1^{14}\) | 66 |

Exponents denote powers of individual irreducible factors, not numerical degree powers. Each candidate irreducible is independently excluded. For an exact guard-line certificate, a finite place preserving a nominal \(d\)-degree gives an upper bound one on the characteristic-zero common factor degree. A candidate line with exact nonzero slope is checked by homogeneous substitution against **all six** equations and a true guard in the exact coefficient field. For the remaining small-degree factors, the full exact common gcd in that field is repeatedly saturated by actual guard polynomials. These checks exclude every common root after field extension, not just base-field residue roots. No conclusion relies on a gcd of bivariate rows excluding isolated intersections.

Together the rank-loss and rank-regular proofs exhaust both physical star orders at the front and the three reflected phases, with both genuine reflected star orders using the same pair. No reflection-symmetric geometry or shared-endpoint product \(J\) is assumed.

## Replay

Use Python 3, SymPy 1.14 and python-flint 0.8. From this packet directory run:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_other_star_rank.py
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python other_star_projection.py

The latter uses the integer resultant/strict bound in the adjacent `sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/guarded_crt.py`. The C multipoint backend is optional and can be supplied as `RK_MP_LIB` using that packet's build command; without it the same certified resultants use direct modular FLINT. On the C backend the CRT coefficient norm, strict reconstruction uniqueness and independent specialization comparisons are all retained. The polynomial proof is paper plus exact replay; the companion scalar Lean source, when present, checks the affine minor, paired-star read, and rank/pivot identities, not the tableau-to-chart ingress or these resultants.
