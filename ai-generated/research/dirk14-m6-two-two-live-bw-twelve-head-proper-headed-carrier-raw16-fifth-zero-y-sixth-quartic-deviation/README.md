# The sixth exterior ratio cannot continue the quartic fitted to the preceding four ratios

**Scope.** Work in the original real width-19 order-14 DIRK \(M_6(2,2)\) case with full \(E_{11}\), both numerical \(q,bw\) pools live, escaping fourth, twelve heads, unique proper formal headed mark and a proper shared headed carrier with retained weighted inverse root at raw16. Assume the two genuine fifth zeros \(A_{13,13}=A_{15,13}=0\). Keep actual terminal raw19, compensating only the earlier inverse pivot18.

Let \(f\) be the anchored quartic (degree at most four) interpolating the four earlier exterior ratios at \(1,y,u,v\). For the genuine new sixth, **\(B_z\ne f(z)\)**. Therefore the actual primitive equation for \(Q=1\) measures the diagonal without an exceptional zero denominator:
\[
 \nu=\frac{If(z)+B_z\Psi_1(z)}{f(z)-B_z}.
\]
This is complementary to the [separate nonzero carrier bracket](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-zero-carrier-exclusion/README.md); we do not use that bracket's nonvanishing in proving this theorem. The regular sixth is not excluded, nor does the physical-stage lower bound change.

## A parameter restriction independent of the sixth clock

For a putative continuation \(B_z=f(z)\), the [primitive identities](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md#1-match-all-actual-earlier-inputs-with-one-quartic) imply that the three polynomials
\[
 T(Q)\coloneqq\frac{I(Qf)+f\Psi_Q}{P},\qquad
        P\coloneqq X(X-1)(X-y)(X-u)(X-v),\quad Q=1,X,X^2,      \tag{1}
\]
all vanish at \(z\). They are genuine quadratics or lower; the common earlier factors have been divided out exactly.

The general [exterior polynomial rank lemma](../dirk14-exterior-polynomial-continuation-rank/README.md) implies that this continuation is impossible unless \(f\) is a monomial or has a repeated nonzero root. Both alternatives force the binary cubic obtained by homogenizing \(f/X\) to have zero discriminant. This use of the binary cubic is intentional: possible leading drops, a multiple origin, and small-degree monomials must not be lost.

Write the cubic as \(aX^3+bX^2+cX+d\). Its discriminant and a second expression used in replay satisfy
\[
 \begin{split}
 \Delta&\coloneqq b^2c^2-4ac^3-4b^3d-27a^2d^2+18abcd,\\
 3\Delta&=4(b^2-3ac)(c^2-3bd)-(bc-9ad)^2 .
 \end{split}                                                   \tag{2}
\]
Neither expression needs division by its leading coefficient. Evaluate (2) on the affine representation of \(f\) [earned on the true fifth curve](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-carrier-second-zero-exclusion/README.md#1-an-affine-rewrite-only-on-the-actual-fifth-curve). Saturating the cleared numerator by the earlier certified guards gives a polynomial \(D(x,\omega)\) of bidegree \((28,17)\). Removed factors divide only coefficient denominators or the earlier guards \(x,x\pm1,x-2,2x-1,\omega,\omega+1,q_2,d_*,N,H,u,u-1,u-x,u-y,v,v-1,v-x,v-y,v-u,B_v,\text{fourth slope},T\) used in the pinned original chart. The physical candidate must satisfy \(D=0\) and the earlier \(F(x,\omega)=0\), with bidegree \((14,8)\).

Their padded resultant in \(\omega\) has degree 459 in \(x\). Its primitive part equals the explicit product in [support.json](support.json). The linear factors and \(x^2-4x+1,5x^2-14x+5\) are excluded by earlier guards; \(x^2-3x+1,x^3-4x^2+6x-5\) by the earlier leading-coefficient analysis; \(x^2-x+1\) cannot vanish over the reals. What remains is a sextic field and one degree-102 field. Their defining polynomials have no proper rational factors: the only common subset sums of irreducible factor degrees among the checked full-degree square-free reductions are zero and the whole degree. In degree 102 it suffices to intersect the degrees \((3,24,75)\) at 41 with \((11,22,34,35)\) at 53.

## Check the actual sixth-row equations

As in the [carrier proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-zero-carrier-exclusion/README.md#3-why-the-finite-field-tests-exclude-real-tableaux), a simple residue of the defining irreducible polynomial for \(x\) gives a place of the original field, and valuations extend to its algebraic extensions. At every place used, \(F\)'s leading coefficient in \(\omega\) is a unit and \(\gcd(\bar F,\bar D)\) is linear. Thus all possible original \(\omega\)'s are integral, and the rational field gcd has degree at most one.

- **Degree six.** The original field is defined by the ascending coefficients \((100,-305,224,-79,39,-18,3)\). The exact earlier rational polynomial \(\omega_*(x)\) in [forbidden.json](forbidden.json) is a common root of \(F,D\) and vanishes on the numerator of \(v-x\) in this number field. At \((p,\bar x)=(43,15)\) the linear residue gcd shows that this is the sole original common root. It would identify two distinct earlier physical clocks.
- **Degree 102.** At \((p,\bar x,\bar\omega)=(47,4,14)\), and independently at \((61,39,59)\), all coefficient denominators used to build the original polynomials (1) are units. At each place all three reductions have degree two, so the leading coefficient of the first quadratic is a unit and a new physical root would be integral. But the gcd of the three reduced quadratics is constant, even over an algebraic closure. No root can reduce to a common zero. We use the actual original ratios and polynomials (1), not just the discriminant as a proxy for a sufficient condition.

This exhausts the fifth-curve possibilities that could allow a sixth exterior ratio equal to the fitted quartic.

## Exact replay

Both modes verify the pinned data and compute the characteristic-zero discriminant and resultant. Standard uses cardinal interpolation, the expanded discriminant and sparse FLINT. Direct uses the two endpoint slopes on the fifth curve, the second expression in (2), and univariate integer Sylvester resultants at all 463 distinct samples needed for the nominal outer degree bound \(8\cdot28+17\cdot14=462\). The original three sixth-row polynomials are rebuilt in two distinct ways and tested at different good places.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

SymPy and python-flint are required in both modes. This is an exact-arithmetic written proof, not a Lean formalization.
