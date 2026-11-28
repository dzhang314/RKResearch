# The fourth clock quadratic and the physical four-row rank are both full

Assume the same actual new-singleton fourth as in [the rank-safe source proof](README.md). Then two more exact gates hold without an ordering.

1. **The genuine fourth clock gate is a quadratic, not just at most quadratic.** The guarded leading coefficient has irreducible bidegree \((5,6)\). On its exact zero locus, project against the remaining \((37,25)\) factor to \(h\). The degree-286 nominal resultant has irreducible factors of degrees 3,12,109,162. Its degree-three and degree-twelve exact fibres both force the inadmissible \(C(u)=0\). At the simple places \((p,h,u)=(19,2,5),(17,7,4)\) of the large factors, both \(u\) equations preserve full degrees 25 and 6, the actual rear graph preserves degree 5, and the simultaneous gcd with the true opposite endpoint and both reflected singleton reads is a unit. No physical phase factor is removed only modulo a prime. Therefore the fourth primitive quotient always has full degree 2 in this chart.
2. **The grade-two evaluations at the literal first four rows are independent.** Write \(\mathsf T\) for the cubic interpolant of their actual defects at offsets \(0,u,2u,w\). Subtracting the already fitted quadratic \(T_2\), the fourth coefficient identity gives exactly
\[
 [Y^3]\mathsf T
 = -\frac{u^3(u-2)(u-1)^2}{D_0(u)(\kappa f+qw)}.
\]
Indeed \(\mathsf T-T_2\) is a scalar times \(Y(Y-u)(Y-2u)\); the asserted scalar follows by inserting the known defect \(g_4\) at the actual fourth. The denominator is a previously proved unit. The \(u=1,2\) cases were excluded by the \((37,25)\) front factor and rear-read certificates in the corresponding rows of [the own-fifth table](OWN-FIFTH.md); **neither of those two table rows uses the fifth chronology**. Their projections use \(u-1,u-2\) directly rather than the own-fifth obstruction. Thus the cubic coefficient is nonzero throughout the actual fourth S chart. The four columns \(\mathbf1,\mathbf y,\mathbf y^{\odot2},\mathbf g\) are independent on the first four rows, since a nonzero cubic interpolant with these four distinct offsets cannot be represented by a quadratic.

The relevant replays are **`python check_leading.py`** and **`python check_prefix_rank.py`** (and `python check_own_fifth.py` for the exceptional-gap certificates). These conclusions improve the actual rank geometry but do not assert a unique common fourth root: the primitive quadratic could still divide the degree-four nodal polynomial. They also do not settle the crossed fifth case. Arguments apply over every characteristic-zero field.

The [portable Lean companion](../../../lean/RKCert/Research/SDIRKEightSingletonFifthScalar.lean) checks the cubic divided-difference identity and rank-safe scalar eliminations for two degree-at-most-two paid fifth rows. It and `proof-audit-fifth.lean` passed pinned stock Lean 4.36.0 with standard axioms only. This is not a native proof of the exact coefficient-field census.
