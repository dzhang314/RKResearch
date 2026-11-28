# High/high disjoint \((1,1)\): the last folded factor forces equal offsets

Use the regular off-diagonal A2/A2 seven-clock setup and notation of the [folded factor packet](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors/README.md). This packet treats \(F\ne0,\ G=0,\ C(s)\ne0\), the one case not treated by the [small-factor exclusions](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-small-factors/README.md) and [shared-curve exclusion](../sdirk-eight-all-dirty-seven-quadratic-both-s-both-two-s-disjoint-hh-rank-curve/README.md). The coefficient field has characteristic zero and need not be ordered. Throughout, \(s=a+b,\ z=ab\) for the actual different later singleton offsets \(a,b\).

## Full univariate projection, without factoring its large output

Since \(F\ne0\), the two genuine graph projections force \(P_1=P_2=0\). Thus \(H\) is a common root of the three actual univariate projections
\[
 A(H)=\operatorname{Res}_s(G,P_1),\quad
 B(H)=\operatorname{Res}_s(G,P_2),\quad
 D(H)=\operatorname{Res}_s(P_1,P_2).
\]
No subtraction of their bivariate gcds is used. Reconstruct \(A\) **exactly** by the existing [integer Hadamard-bounded CRT algorithm](../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md#deterministic-exact-reconstruction-not-a-modular-search). The exact degree is \(7650\); the true nonzero \(H+2\) removes its exact power \(58\), giving \(A_{\rm trim}\) of degree \(7592\). At \(p=100003\) the degree is still \(7592\), so the leading coefficient is a unit. The modular \(B,D\) have degrees \(8240,11544\); it is sufficient to compute their nominal reductions, not their full integer coefficients. The modular gcd of \(A_{\rm trim},B,D\) is irreducible of degree \(16\).

The exact coordinate file records a monic degree-\(16\) polynomial \(f(H)\) and an element \(s_0\) of \(\mathbb Q[H]/(f)\). Set \(z_0=s_0^2/4\) there. Its coefficients are only a receipt to be checked, not unsupported data from the large factorization. The checker verifies that the reduction of \(f\) is the modular gcd and is irreducible, and that \(G,P_1,P_2\) vanish exactly at the recorded \(H,s_0\) in the resulting irreducible number field. In particular the rational \(f\) divides all three exact outer projections. It also divides \(A_{\rm trim}\), since it is coprime to \(H+2\).

To see that **all** actual characteristic-zero \(H\) roots are covered, take a primitive exact common divisor in \(\mathbb Z[H]\); its leading coefficient divides the leading coefficient of \(A_{\rm trim}\), so its degree is preserved modulo \(p\). Its reduction divides the tested modular gcd, which gives an upper bound \(16\) for the entire rational common gcd. Since the exact \(f\) already supplies degree \(16\), that is the full common support. This argument does not infer a common root or a lift from a modular point alone.

## The exact field fibre is diagonal

At the place with residue field \(\mathbb F_{100003^{16}}\) furnished by the irreducible reduction of \(f\), the three \(s\)-rows retain degrees \(37,58,65\) and have linear joint gcd; the checked exact \(s-s_0\) already divides all three. To bound the exact common degree, a monic divisor of a unit-leading integral polynomial is integral at that place, and dividing the other rows by a monic integral divisor preserves integrality. Its reduction therefore retains degree. The exact joint \(s\)-gcd is consequently linear, fixing \(s=s_0\) throughout all extensions of the exact parameter field.

At \(s=s_0\) the five genuine folded \(z\)-rows similarly retain degrees \(7,10,11,10,9\) at that place, with linear joint gcd. The receipt directly checks that all five rows vanish at \(z=z_0\) exactly in the number field. The same degree comparison forces \(z=z_0\) for every candidate. Consequently
\[
 (a-b)^2=s^2-4z=s_0^2-4z_0=0.
\]
This contradicts the off-diagonal guard \(a\ne b\). There is no assertion that the candidate diagonal receipt is a genuine tableau. The proof does not require the actual quadratic in \(a,b\) to split over the exact parameter field, and no residue vanishing of an otherwise nonzero guard is used.

## Replay and classification

With SymPy 1.14 and python-flint 0.8, run `SYMPY_GROUND_TYPES=flint python check_large_factor.py` in this directory. This uses the exact guarded CRT implementation, with no coefficient cache. The optional `--fast-library` points to the [multipoint C accelerator](../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md#replaying); the full exact reconstruction takes several minutes even with it. The `--field-only` switch checks the modular/field receipt while deliberately skipping the exact leading-degree reconstruction; it is not the full proof by itself. The [native Lean scalar gates](../../lean/RKCert/Research/SDIRKEightDirtySevenBothSingletonBothTwoSDisjointHHLargeFactor.lean) certify the folded discriminant and diagonal inference, not the high-degree arithmetic or the tableau ingress.

Together with the [scope ledger](SYNTHESIS.md), this finishes the disjoint \((1,1)\) case, not the separate mixed-count disjoint case or all ten stages. The general numeric stage interval remains unchanged.
