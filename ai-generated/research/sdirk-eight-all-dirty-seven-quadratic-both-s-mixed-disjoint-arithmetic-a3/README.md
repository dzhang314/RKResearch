# Mixed-count disjoint \((2,1)\): arithmetic SDD versus reverse A3

This packet excludes the regular arithmetic-SDD / reverse-A3 case in the [characteristic-zero mixed-count disjoint chart](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md). Both endpoints are singleton, the three observed D labels are distinct, and the previous boundaries allow \(\lambda\ne1,\Delta\ne0\) and [noncentral, non-antipodal D labels](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-odd-boundary/README.md). It does not assume that an ordered field or one common actual second gap exists.

Use the shared true [measured quadratic and cleared reverse reads](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-paid-phases/README.md). Project the two cleared paid reverse rows and the rear S graph row in \(r\) against \(M(r)\), retaining true denominator guards. Denote the resulting bivariate rows by \(A,B,C\), with \(A\) from the S graph, \(B\) from the later reverse D, and \(C\) from the reverse S. In \((H,u)\) their bidegrees are \((27,18),(127,97),(73,61)\) after true \(r\)-independent guard removal. The exact first projection \(A\) is irreducible.

Reconstruct the full univariate \(P=\operatorname{Res}_u(A,C)\) by the existing exact Hadamard-bounded CRT. It has degree \(2163\); the true pure \(H\) guard factors leave degree \(1699\). The irreducible factors have (degree, multiplicity)
\[
 (8,1),(36,1),(433,1),(982,1),(2,2),(4,2),(4,19),(8,19).
\]
The degrees \(36,433,982\) fail to divide the gcd of the nominal reductions of \(\operatorname{Res}_u(A,B)\) and \(\operatorname{Res}_u(B,C)\) at \(p=100003\). If such a primitive integer factor were a characteristic-zero divisor of both exact univariate projections, its reduction would divide both. This is only a sound non-divisibility certificate, not a residue-candidate exclusion. All leading losses of the actual \(r\) and \(u\) rows are allowed by the nominal resultant vanishing identities.

## All five remaining exact fields

In each irreducible rational \(H\)-field, take the exact specializations of \(A,B,C\) as polynomials in \(u\). A fixed simple place preserving the degree of at least one positive-degree specialized row, with unit leading coefficient, bounds the exact monic joint gcd degree from above by the finite residue gcd degree: its roots are integral at the place, and exact monic division preserves integrality. Compare with an exact divisor supported on the stated true guard. The replay computes this divisor by the joint gcd with a sufficient power of that guard, verifying its exact degree.

| \(H\) degree, multiplicity | Fixed simple place \((p,H\bmod p)\) | Joint \(u\)-degree upper bound | Exact common support |
|---|---|---:|---|
| \(8,1\) | \(1009,305\) | 1 | \(k(u)=0\) |
| \(2,2\) | \(1009,35\) | 0 | Unit gcd |
| \(4,2\) | \(1033,579\) | 1 | \(M(0)=0\) |
| \(4,19\) | \(997,81\) | 3 | \(L_4(p)=0\) |
| \(8,19\) | \(997,384\) | 3 | \(L_4(p)=0\) |

In the degree-two case \(H^2-6H-6=0\), all three global nominal \(u\)-degrees drop. The checker first computes their actual exact degrees \(17,95,59\) in that abstract field, then checks the unit gcd and stability of those degrees at the place. This field is not silently discarded at the leading drop. Every nonunit case has exact guard-divisor degree equal to the upper bound, exhausting every root in any characteristic-zero extension. No true nonzero guard is assumed to stay nonzero modulo the chosen primes.

Run `SYMPY_GROUND_TYPES=flint python check_a3.py` with SymPy 1.14/python-flint 0.8. Optional `--fast-library` takes the existing exact [multipoint CRT accelerator](../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md#replaying). Use the scalar Lean gates in the earlier [measured quadratic packet](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-paid-phases/README.md); this field census is exact arithmetic, not an end-to-end native Lean proof. Arithmetic SDD versus reverse A2 is separate. The numerical stage interval is unchanged.
