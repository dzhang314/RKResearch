# Mixed-count disjoint \((2,1)\): arithmetic SDD versus reverse A2

This completes the last regular law pair in the [characteristic-zero mixed-count disjoint chart](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-rank/README.md). The actual forward prefix is arithmetic S,D,D, the actual opposite prefix is A2 with one later D and one later S, and the observed D labels are pairwise distinct. The earlier complete boundaries permit \(\lambda\ne1,\Delta\ne0\) and [noncentral, non-antipodal D labels](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-odd-boundary/README.md). Coefficient fields need not be ordered.

Use the [actual measured quadratic, two cleared reverse reads, and graph-paid A2 S substitution](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-paid-phases/README.md). After projecting in \(r\) against the true cubic \(M(r)\), let \(A,B,C\) be the S graph, paid reverse D and paid reverse S projections in \((H,u)\). Their exact bidegrees, after true \(r\)-independent guards, are \((54,36),(73,61),(78,72)\); \(A\) is irreducible.

## Exact univariate projection and non-divisibility

Reconstruct the full univariate \(P=\operatorname{Res}_u(A,B)\) by the exact Hadamard-bounded CRT. Its degree is \(4332\); removing only true pure \(H\) guard factors leaves degree \(3412\). Its complete rational irreducible degree/multiplicity list is
\[
 (8,1),(940,1),(2018,1),(4,2),(2,3),(4,36),(8,36).
\]
The two large irreducibles fail to divide the gcd of the nominal reductions of \(\operatorname{Res}_u(A,C)\) and \(\operatorname{Res}_u(B,C)\) at \(p=100003\). If a primitive integer factor divided both exact univariate projections, it would divide both reductions. This use of a prime certifies non-divisibility of integer polynomials, not the nonexistence of a characteristic-zero lift of some candidate point.

## All five remaining parameter fields

The exact small \(H\) factors are in `field_receipt.json`. At each, specialize \(A,B,C\) exactly in the abstract rational field first. A fixed simple prime place with a preserved leading coefficient bounds the exact joint \(u\)-gcd degree by its finite degree there. The reason is integrality of a monic divisor of a unit-leading integral polynomial, and preservation of integral coefficients under exact monic division. The four nonunit cases each have an exact common linear factor supported on a true guard. The replay raises this common factor to the degree upper bound and verifies that it divides every specialized row **exactly**.

| \(H\) factor degree, multiplicity | Fixed simple place \((p,H\bmod p)\) | Degree upper bound | Exact support |
|---|---|---:|---|
| \(8,1\) | \(1009,305\) | 1 | \(k(u)=0\) |
| \(4,2\) | \(1033,579\) | 1 | \(M(0)=0\) |
| \(2,3\) | \(1009,35\) | 0 | Unit gcd |
| \(4,36\) | \(997,81\) | 6 | \(L_4(p)=0\) |
| \(8,36\) | \(997,384\) | 6 | \(L_4(p)=0\) |

The degree-two field \(H^2-6H-6=0\) is a genuine leading-drop case for the *projections*: the actual exact \(u\)-degrees are \(35,58,70\), lower than the respective global \(36,61,72\). Thus the nominal projected resultants vanish on it even if there is no common finite \(u\), and it cannot be dropped for that reason. Its three reduced rows preserve those **actual** degrees and have unit gcd. The other four fields have genuine common finite guard roots in the exact univariate specialization. These facts separately verify nominal univariate membership of each small \(H\) factor, with the full replay also checking the five factors against the exact integer projection and non-divisibility screen. No nonzero candidate guard is assumed to specialize to a unit.

## Replay

Run `SYMPY_GROUND_TYPES=flint python check_a2.py` with SymPy 1.14/python-flint 0.8; `--fast-library` accepts the existing exact [multipoint accelerator](../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md#replaying). The full exact computation takes several minutes. The `--fields-only` flag deliberately skips the large exact resultant while checking the small exact fields and their nominal membership, not the full branch exclusion by itself. The scalar Lean gates used are the prior [measured quadratic gates](../sdirk-eight-all-dirty-seven-quadratic-both-s-mixed-disjoint-paid-phases/README.md); the polynomial reconstruction, fibre verification, and full tableau ingress are not native Lean. See the [complete chronology ledger](SYNTHESIS.md) for scope. The global stage interval is unchanged.
