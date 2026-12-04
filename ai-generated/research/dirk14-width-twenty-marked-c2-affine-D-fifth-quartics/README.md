# The affine \(D\) mesh forces five fixed explicit-fifth quartics

**Scope.** Use the real marked width-20 order-14 \(C(2)\) chart \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\). Assume either the literal origin is the only nonterminal weighted clean row, or there are no nonterminal weighted clean rows and there is a repeated dirty clock zero. The fourth and fifth proper dirty heads are nonzero. If the fifth is explicit, its clock is one and the unordered first-four proper clocks are the roots of one of **five fixed rational quartics**. Moreover no proper dirty clock can repeat anywhere in this explicit-fifth branch. This does not exclude the five quartics themselves, an explicit fourth, or a cleanless chart with no repeated zero.

## 1. The fourth must be live even with dirty repetitions

In the first alternative the genuine origin cardinal gives the head product \(wR=D\) on dirty rows, with \(\deg R\le1\) and \(D=L_7'/56\). In the second, the [rank and repeated-head dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) gives \(wR_2=xD\), \(\deg R_2\le2\), and different true head values on the two dirty zeros. Hence \(R_2(0)=0\), and cancellation of \(x\) gives \(wR=D\) at every **nonzero** dirty clock, with \(\deg R\le1\). No divided value at zero is asserted. In either case the [rank-three chronology](../dirk14-width-twenty-marked-c2-live-rank-three-chronology-transfer/README.md) and the same three-primitive argument in the gap after the third, as detailed in the [interposition proof](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md), pay an uninterrupted first-four proper prefix through three live donor heads. This prefix fact does not need a live fourth.

The [fixed dead-fourth calculation](../dirk14-width-twenty-marked-c2-fourteen-live-origin-clean-fourth-head/README.md#1-a-fourth-zero-head-would-be-at-a-fixed-proper-root-of-d) transfers with the following explicit scope check.

* A zero head at the fourth proper clock \(r\) still gives \(D(r)=0\) directly from the product. Its ghost taps vanish by \(AK\subset F_7\), and \(A\mathbf w,A(C\mathbf w)\) vanish at that row. The sole earlier retained rows are the literal origin and the three proper donors; the literal origin head and its positive scalar powers are zero. Its exact scalar quadrature through degree six therefore has the same three-donor Uvarov cubic and the same two genuine zero head-read equations.
* Those equations give the same donor head values up to scale from the barycentric numerator \(N\). The polynomial \(\operatorname{rem}_U(ND(rt)/t)\) agrees with the scaled affine \(R(rt)\) at all three proper donors by the product. This uses division by their nonzero normalized clocks, not by \(R\). Thus the earlier coefficient certificate fixes the nonzero diagonal at every \(r\), even when \(R\) shares some root with \(D\).
* On \(p=x(x-r)V_3\), with \(V_3\) the first-three proper hull, the earlier commutator makes the fifth proper dirty explicit. Any additional retained row between these proper debuts has a previously seen clock or zero, so both \(p\) and \(xp\) vanish on it. Their principal images are still zero through the fifth. The two quotient primitives in [the fixed-place conclusion](../dirk14-width-twenty-marked-c2-fourteen-live-origin-clean-fourth-head/README.md#2-its-next-proper-dirty-row-gives-incompatible-primitives) use only the global head products at the first three and the fifth proper clock, not the fifth head's inverse, nor a condition on repeated clocks elsewhere. The same characteristic-zero coprimality contradiction follows without a new residue calculation.

Thus the fourth head must be live in both alternatives, regardless of repetitions. The [no-interposition result](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md) then applies and also makes the fifth head live.

## 2. An extra moment determines the Jacobi pencil

If the fifth is explicit, use the [uninterrupted fifth flag](../dirk14-width-twenty-marked-c2-uninterrupted-fifth-live-clock-flag/README.md), with actual fifth clock one and \(\sigma=-7,\ldots,-3\). Denote the monic first-four and first-five hulls by \(U_4\) and \(V_5=(t-1)U_4\). The actual five-node functional \(\mathcal M\), with weights proportional to \(t_i/(w_iV_5'(t_i))\), agrees with the normalized density \(t(1-t)^m\,dt\) on polynomials of degree at most seven, where \(m=-\sigma-2\). All five clocks are nonzero. From \(wR=D\) with affine \(R\) at all five, barycentric interpolation gives the **additional** identity
\[
                   \mathcal M(D(t)/t)=0
\]
because its unnormalized sum has numerator \(R(t_i)\) over \(V_5'(t_i)\). No quadrature exactness for a rational integrand is assumed. On the five actual clocks, \(D(t)/t\) agrees with the polynomial \((D(t)-V_5(t)/V_5(0))/t\), of degree five, since \(D(0)=1\). Consequently the exact polynomial moment gives
\[
            U_4(0)\int_0^1 (1-t)^m D(t)\,dt
                           =\int_0^1 (1-t)^{m+1}U_4(t)\,dt.
\]
The constant \(U_4(0)\) is nonzero by the actual nonzero clocks.

Let \(P_3,P_4\) be the two monic orthogonal polynomials for \(t(1-t)^{m+1}dt\) of those degrees. In \(U_4=P_4+\alpha P_3\) the equation is linear in \(\alpha\), with nonzero coefficient in each case. All five \(D\)-integrals on the left are \(1/56\). The exact results are below, displaying the primitive positive-leading version of \(U_4\).
\[
\begin{array}{c|c|l}
 \sigma&\alpha& U_4\text{ up to scale}\\\hline
 -7&1/84&4004t^4-5291t^3+2244t^2-341t+14\\
 -6&27/455&3575t^4-4895t^3+2145t^2-335t+14\\
 -5&11/117&1485t^4-2145t^3+990t^2-162t+7\\
 -4&4/33&165t^4-255t^3+126t^2-22t+1\\
 -3&63/440&240t^4-402t^3+216t^2-41t+2
\end{array}
\]

## 3. None of these affine meshes can have a proper repeated clock

Let \(\mu_i\) be the normalized four-node weights proportional to \(t_i/(w_iU_4'(t_i))\). The first-four exact polynomial moments were proved through degree six for the density proportional to \(t(1-t)^{m+1}\). Apply this quadrature to \(P_3(t)U_4(t)/(t-t_i)\), of degree six. Its integral is the positive squared norm of \(P_3\), since \(U_4/(t-t_i)\) is monic of degree three. Its actual node sum is \(\mu_iP_3(t_i)U_4'(t_i)\). Therefore the first-four heads are \(w_i\) proportional, by one nonzero common factor, to \(t_iP_3(t_i)\).

The unique affine \(R\) up to that same scale is thus the residue of \(D/(tP_3)\) modulo \(U_4\); the quotient denominator is nonzero on the four actual nodes. The exact residues are
\[
\begin{array}{c|l|c}
 \sigma&R\text{ up to scale}&\text{zero of }R\\\hline
 -7&46t-43&43/46\\
 -6&162t-151&151/162\\
 -5&77t-71&71/77\\
 -4&26t-23&23/26\\
 -3&9t-7&7/9
\end{array}
\]
None of these zeros is a root of \(D\). At a repeated proper dirty clock, the same fixed product \(wR=D\) on its unequal physical heads requires \(R=D=0\), a contradiction. This excludes an explicit fifth with any proper repeated clock in the two affine-\(D\) situations, including a repetition long after the five fixed-clock debuts. It does not assert that any allowable clock order extends to an order-14 tableau.

## Replay

Both exact modes verify the five affine pencil equations, quartic coefficients and absence of common denominator roots. The source proof of the fourth-head exclusion is pinned and transferred by the hypotheses above. There is no standalone Lean theorem or unrestricted stage-bound improvement.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
