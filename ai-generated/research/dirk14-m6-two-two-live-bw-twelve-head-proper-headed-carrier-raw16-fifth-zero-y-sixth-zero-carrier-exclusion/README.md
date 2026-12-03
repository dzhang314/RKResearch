# A genuine sixth exterior clock has a nonzero carrier bracket

**Theorem (real, scoped).** Consider the original width-19, order-14 DIRK case with full `E₁₁`, the `M₆(2,2)` branch, live numerical `q,bw` pools, escaping fourth, twelve heads, unique proper formal headed mark, and proper shared headed carrier with weighted inverse root at physical stage 16. Assume the two actual fifth-row zeros \(A_{13,13}=A_{15,13}=0\). Retain literal raw19 and compensate only the earlier inverse pivot18. At the new sixth exterior clock, \(V_P(z)\ne0\), with **no assumption on the sixth diagonal or on either primitive bracket**. Earlier results had only shown, conditionally on \(V_P(z)=0\), that the two primitive brackets would both have to be nonzero; this proof rules out that last possibility as well.

The consequence is that after the earlier physical data and the new clock \(z\) are fixed, both the sixth ratio and its diagonal are determined: the [actual carrier equations](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-consecutive-sixth-ingress/README.md#3-a-degree-five-lift-that-reads-the-actual-sixth-without-a-grade-eight-budget) give
\[
 B_z=\frac{I^2P(z)}{V_P(z)},\qquad
 \nu=\frac{IP(z)-B_z\Psi_U(z)}{P(z)} .
\]
The denominator \(P(z)\) is nonzero because \(z\) is a new, nonzero exterior clock. We do not exclude any tableau for which the carrier bracket is nonzero; there is no new overall stage lower bound here.

## 1. Three necessary equations at the same physical sixth

Write \(1,x,y,u,v,z\) for the first six distinct weighted clocks, at raw stages 17 down to 12, in that chronological order. The [primitive difference identities](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md#2-cancel-the-sixth-diagonal-twice-without-higher-grades) use \(I\) for integration from zero, \(P=X(X-1)(X-y)(X-u)(X-v)\), and \(f\) for the anchored quartic whose four earlier exterior values are the physical ratios \(B_s\). In their notation, put
\[
 J_P\coloneqq I^2P/X^3,\qquad
 H\coloneqq (I^2 f\,V_f-I^3 f\,W_f)/(X^2P).                 \tag{1}
\]
These are exact ordinary polynomial quotients: at each earlier exterior the calibrated brackets satisfy \(B_s(W_f,V_f)(s)=(I^2f,I^3f)(s)\), and the numerator of \(H\) is triply anchored. At the new physical clock \(H(z)=0\). The division in (1) matters: the *undivided* cross artificially includes earlier exterior zeros. The underlying identities read \(B_zW_f(z)=I^2 f(z)\), \(B_zV_f(z)=I^3 f(z)\), and \(B_zV_P(z)=I^2P(z)\).

It suffices to prove that \(J_P,V_P,H\) have no common zero at the physical \(z\). In fact \(J_P\) is a quartic with constant leading coefficient \(1/42\). The earlier fifth equation gives the primitive integer polynomial \(F(x,\omega)=0\), of \(\omega\)-degree eight. The earlier [leading-coefficient exit](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-leading-x-exclusion/README.md) and [linear-factor exit](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-linear-factor-exclusion/README.md) apply without a sixth diagonal assumption.

## 2. Project only the carrier equation, then retain the original clock

Use the [paid construction of the carrier resultant](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-carrier-second-zero-exclusion/README.md#2-only-one-outer-norm-is-necessary). Subtracting \(42[X^4]V_P\,J_P\) from \(V_P\) gives a cubic without dividing by a possibly vanishing parameter. Its padded \(X\)-resultant with \(J_P\), after clearing and saturation by the earlier certified guards, gives the integer polynomial \(A_0(x,\omega)\) of bidegree \((124,92)\). Every actual common zero of the two original polynomials makes \(A_0=0\). This is a necessary condition only: from now on we will test **the original three sixth polynomials**, not just the projection.

The primitive part of \(\operatorname{Res}_\omega(F,A_0)\) has degree 2256. The explicit coefficient lists and multiplicities of its complete factor product are in [support.json](support.json). Low-degree factors are excluded by the actual earlier guards \(x,x\pm1,x-2,2x-1,x^2-4x+1,5x^2-14x+5\), the earlier leading-coefficient exit for \(x^2-3x+1\) and \(x^3-4x^2+6x-5\), or the real inequality \(x^2-x+1>0\). The possible irreducible degrees left are
\[
                    4,6,14,48,51,59,60,233.                  \tag{2}
\]
There is one possible factor at each listed degree. The replay proves irreducibility over the rationals without presuming a numerical or symbolic factor assignment: for each polynomial, its degree is preserved at several primes and its reduction is square-free. Any proper rational factor's degree would be a subset sum of the irreducible degrees of *every* such reduction, but intersection leaves only zero and the full degree. Exact equality with the product, up to constant, checks that the list is exhaustive.

## 3. Why the finite-field tests exclude real tableaux

For each irreducible polynomial in (2), use a prime where its leading coefficient is a unit and a **simple rational root** \(a\) of its reduction. By Hensel lifting, this embeds the original abstract number field generated by \(x\) into \(\mathbb Q_p\) with residue \(a\); any further algebraic extension can be embedded in an algebraic closure of that field. The equations \(F,A_0\) have integral coefficients there. At every place used, the full leading coefficient of \(F\) is a unit, so an actual \(\omega\) is integral. The residue gcd in \(\omega\) is linear. Moreover an original common monic factor would divide \(F\) after unit normalization and is integral; its reduction has the same degree. Thus there is at most one original common root, and its residue, if it exists, is the unique residue root recorded below. The argument does not require \(A_0\)'s leading coefficient to survive, or the rank of a matrix after specialization to represent its rank before specialization.

For degrees 6,14,4 we reuse the three *explicit rational polynomials in \(x\)* for \(\omega\) from the [two-bracket calculation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-pair-brackets-zero-exclusion/README.md#2-characteristic-zero-projection-and-explicit-forbidden-roots). In the original number fields the replay verifies that each is a root of both \(F,A_0\), and that it vanishes on the numerator of the physical gap \(v-x, v-1, u-y\), respectively. At places \((p,a)=(43,15),(37,9),(61,23)\) the gcd of **just the two** reductions \(F,A_0\) has degree one, so these known forbidden roots exhaust the original possibilities even without the extra bracket hypothesis. No residue collision is substituted for an actual collision.

For the remaining fields the standard replay uses these residues:
\[
\begin{array}{c|rrr|r}
\deg(x)&p&a&\overline\omega & \deg\gcd(\overline J_P,\overline V_P)\\\hline
48&47&26&15&1\\
51&59&15&26&1\\
59&37&5&16&2\\
60&37&5&16&2\\
233&37&15&1&1
\end{array}
\]
At each place, the arithmetic checks that every denominator used to compute the earlier physical ratios, distinct-node interpolants, and original \(J_P,V_P,H\) is a unit there. The divisions in (1) commute with specialization: their divisors are monic, and the identities have exact zero remainder. In particular \(J_P\) has full degree four with leading coefficient \(1/42\), so any actual finite \(z\) is integral. In each row we compute
\[
             \gcd(\overline J_P,\overline V_P,\overline H)=1 .          \tag{3}
\]
An original common sixth would reduce to a common root, even over an algebraic extension of the residue field. Equation (3) is impossible for such a reduction. The direct replay repeats this part of the proof at a different prime for **each** high-degree field.

All exclusions apply to every real embedding covered by the polynomial factorization, not just to real numbers with some presumed residue. Hence the actual carrier bracket at this sixth cannot vanish.

## Replay

These are exact arithmetic checks of a written theorem, not a Lean formalization. Standard uses cardinal interpolation and multivariate integer resultants. Direct uses Newton interpolation, the expanded cardinal carrier formula and a fraction-free first Sylvester determinant. It verifies the *entire* outer integer resultant up to a nonzero scale on 2281 distinct samples, one more than the padded degree bound 2280, with both input leading coefficients checked at every sample. The two modes use distinct tame places above each high-degree field.

From this directory, with SymPy and python-flint:

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
