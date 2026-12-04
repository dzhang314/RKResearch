# Six diffuse contrasts cannot carry a clock-one factor

**Theorem.** In the original real width-25 order-sixteen diffuse many-label chart of the [saturated six-contrast proof](../erk16-many-seed-diffuse-six-saturated/README.md), let \(Z_6\) be the monic nodal polynomial on six true numerical contrast labels and \(Q_0\) the actual cubic base. Then
\[
                              Y-1\nmid Z_6Q_0 .
\]
This statement does not suppose those numerical labels have only six physical sites, and does not identify numerical \(y=1\) with the literal origin. In particular, a remaining six-contrast diffuse chart has a dead offseed literal origin and no numerical contrast at 1.

The actual normalized right-stop data give \(a,b=sa\ne0\), \(s\ne0,1,3/4\), and the monic cubic
\[
 Q_0(Y)=\frac{a^3}{105p}
     \left(3pJ_3(Y/a)-(5s-2)(7s-6)J_2(Y/a)\right),\qquad p=4s-3 .
\]
All definitions and guards come from the [right-stop normalization](../erk16-many-seed-diffuse-five-cubic-contrasts/README.md). If the product has a factor \(Y-1\), its quotient \(T=Z_6Q_0/(Y-1)\) lies in the beta Jacobi span \(B_6,B_7,B_8\) by the true scalar moment law, exactly as in the saturated proof.

If \(Q_0(1)=0\), then no true contrast has numerical label 1. The seed-origin **arithmetic system** of the saturated theorem already excludes this data, since it uses only \(Q_0(1)=0\) and the two actual contrast clocks in \(Z_6\), not the physical reason for the polynomial root. If \(Q_0(1)\ne0\), the node 1 belongs to \(Z_6\). When \(a,b\ne1\), the contrast-origin arithmetic system already excludes this, again without requiring that label to be the literal origin. The only new possibilities are \(a=1\) or \(b=1\), which are disjoint.

## Exact endpoint branches

* If \(a=1\), the monic degree-four divisor of \(T\) is \((Y-s)Q_0(Y)|_{a=1}\).
* If \(b=1\), then \(a=1/s\), and the monic degree-four divisor of \(T\) is \((Y-1/s)Q_0(Y)|_{a=1/s}\).

In either case any overlapping \(Q_0\)-root retains its multiplicity; the displayed divisor is an actual factor by the product expression. Form the four coefficient rows of the remainders of \(B_6,B_7,B_8\) modulo the divisor. Each degree-\(n\) column can be cleared by \(p^{n-3}\) for the first branch and by \(p^{n-3}s^n\) for the second. For the latter, setting \(X=sY\) makes the degree-four divisor monic after multiplication by \(s^4\), with coefficients in \(\mathbb Q[s,1/p]\), and \(s^nB_n(X/s)\) is polynomial in \(X,s\). Perform the monic reduction on that scale and return to \(Y\) to get the stated clearing. All clearing factors are nonzero at a possible tableau.

The exact rational replay checks that the gcd of the four maximal minors is \((s-3/4)^7\) in the first branch and \(s^6(s-3/4)^7\) in the second, each monic. Both support only forbidden values of \(s\), and hence neither endpoint branch admits a nontrivial kernel for \(T\). This closes the factor-\(Y-1\) case without any physical-order assumption about another numerical unit.

Finally the literal origin, if a true seed, forces \(Q_0(1)=0\) by a pure lift. If it belongs to \(J\), either \(Q_0(1)=0\) or its label belongs to \(Z_6\). Both alternatives are now impossible. An origin outside the seeds and \(J\) has \(d_o=b_o=0\) because \(y_o=1\), proving the stated dead-origin necessity. This is a written scoped exclusion with exact arithmetic, not an unconditional stage floor.
