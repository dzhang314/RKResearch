# The late silent singleton resonance requires two nonconstant affine polynomials

**Scope.** Use the real marked width-20 order-14 \(C(2)\) chart with thirteen singleton dirty rows, four literal ghost axes, two actual clean rows, and \(F_5\subset K\), \(f_5=3\). The [late-resonance packet](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-fifth-resonance/README.md) gives a nonzero explicit fifth dirty clock and a four-node moment recurrence with effective endpoint at precisely that fifth clock whenever at least five dirties precede the proper clean. We derive an additional exact polynomial identity, exclude either affine polynomial being constant, and constrain the actual sixth row when it precedes the proper clean. The remaining nonconstant fit is not excluded.

Let \(d=z_5\ne0\) be the fifth dirty clock, \(t_i=z_i/d\) for \(1\le i\le5\), and \(t_5=1\). Use the genuine grade-six head \(P=D/(x-r)\) with \(D=L_7'/56\) and the proper clean at \(r\). Let \(\eta\) be the scalar multiplier in the first-four divided differences of the preceding packet and \(\sigma=1/\eta\); that packet pays \(\eta\ne0,-1\). Define
\begin{equation}
 U(t)\coloneqq\prod_{i=1}^4(t-t_i),\qquad
 H(t)\coloneqq\int_0^t u\,U(u)\,du,\qquad
 \widehat P(t)\coloneqq P(dt).
\end{equation}
The roots \(t_1,\ldots,t_4\) are distinct and different from zero and one, and all five physical \(\widehat P\)-values are nonzero.

## 1. A true grade-five input identifies the two affine polynomials

The four-node affine condition in the preceding packet gives an affine \(S\) such that
\[
      \widehat P(t_i)S(t_i)=t_i^2(t_i-1)U'(t_i)\qquad(1\le i\le4).
\]
In particular all four \(S\)-values are nonzero. The physical input \(x\prod_{i=1}^4(x-z_i)\) passes the actual grade-five affine cut. Its principal inputs vanish through the fourth, and its principal \(A\)-image vanishes through the fifth by the explicit fifth diagonal. Thus its primitive at the first five dirties is affine times \(P\). After dilation this gives an affine \(L\) such that
\[
                            H(t_i)=\widehat P(t_i)L(t_i)\qquad(1\le i\le5).
\]
Here \(L\ne0\), since otherwise the degree-six \(H\), already double at zero, would have five more distinct roots.

The five-node recurrence has parameter \(1+\sigma\) in the normalized first-order summation identity. Apply it to the degree-four test \(U\). At the four interior nodes only the derivative term remains, with sum \(\sum_i S(t_i)/[(1-t_i)U'(t_i)]\). At the endpoint the contribution is \((1+\sigma)/\widehat P(1)\). Partial fractions for \(S/U\) therefore give
\[
                           \widehat P(1)S(1)=-(1+\sigma)U(1).
\]
In particular \(S(1)\ne0\).

## 2. The affine primitive fit is an exact polynomial identity

In the four-node first-order summation, replace the actual moment weights by the preceding formula for \(S\). Using the coefficients of the simple poles of \(S\varphi/U^2\) for \(\deg\varphi\le5\), as in the [quartic proof](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-fifth-resonance/README.md#3-neither-fourth-hull-fit-is-possible-for-the-fixed-head), gives at each of the four nodes
\[
   \frac{U''(t_i)}{U'(t_i)}
        =\frac{S'(t_i)}{S(t_i)}-\frac{2}{t_i}+\frac{\sigma}{t_i-1}.
\]
For clarity, the normalized summation after the substitution is, up to a common factor, the sum of \(S\varphi'+S(2/t-\sigma/(t-1))\varphi\) with weights \(1/U'(t_i)^2\). The pole coefficients have sum zero. Their difference is supported on four distinct nodes, which can be separated by the polynomial tests.

The polynomial \(S H-t^2(t-1)L U'\) vanishes at all four nodes and has degree at most seven. Divide it by \(U\). At \(t_i\) the quotient is the derivative of the numerator divided by \(U'(t_i)\). Using \(H'=tU\) and the preceding formula, this quotient equals
\[
        -t_i^2\big((1+\sigma)L(t_i)+(t_i-1)L'\big).
\]
Both the quotient and this displayed polynomial have degree at most three; the four matches therefore prove the exact identity
\[
 S\,\frac{H}{t^2}=(t-1)L U'-\big((1+\sigma)L+(t-1)L'\big)U .
\]
In particular the coefficients of \(t^5\) give \(S'=6(2-\sigma)L'\).

If \(\sigma=2\), \(S\) is constant. The interior node equation then gives the polynomial differential equation
\[
 t(t-1)U''-2U'-12U=0.
\]
It forces the monic \(U=(t-1)^3(t-1/3)\), impossible since \(U(1)\ne0\). Thus \(\sigma\ne2\), and either both \(S,L\) are constant or both are nonconstant.

For the nonconstant case normalize their common scale so that \(L=a+t\) and \(S=b+6(2-\sigma)t\). In the four-node formula the polynomial
\[
 t(t-1)S U''+\big(2(t-1)S-\sigma t S-t(t-1)S'\big)U'
\]
is \((\alpha+4(4-\sigma)S't)U\) for some scalar \(\alpha\), by degree and its four zeros. Differentiate the exact identity above and use \(H'=tU\). With \(B=(1+\sigma)L+(t-1)L'\) this gives
\[
      S^2=L\big(\alpha+4(4-\sigma)S't\big)-S(tB'+2B)+t S' B .
\]
The constant and linear coefficients eliminate \(\alpha\), yielding the necessary quadratic equation
\[
   b^2-2b+a(11\sigma-28)b
       +30a^2(\sigma-2)(\sigma-3)-6a(\sigma-2)=0 .
\]
This equation has no division by \(a\) or \(b\). The proof also shows that \(S\) and \(L\) cannot share a root: in the displayed identity such a root would have to be zero or one by the \(tS'B\) term. The value one is excluded by \(S(1)\ne0\). For a shared root zero, the constant term of the exact primitive identity would give \(0=L'U(0)\), impossible. None of these equations claims a real solution exists.

## 3. The constant case is excluded by the fixed Lobatto head

If \(S,L\) are both constant, both are nonzero. Compare coefficients of the exact primitive identity using \(H/t^2=\sum_{k=0}^4 [t^k]U\,t^k/(k+2)\). The leading term gives \(S/L=6(3-\sigma)\), so \(\sigma\ne3\). The remaining terms determine the monic quartic successively:
\[
 U(t)=t^4-\frac{20}{8-\sigma}t^3+
       \frac{120}{(8-\sigma)(7-\sigma)}t^2
       -\frac{240}{(8-\sigma)(7-\sigma)(6-\sigma)}t
       +\frac{120}{(8-\sigma)(7-\sigma)(6-\sigma)(5-\sigma)} .
\]
Each denominator here must be nonzero, by those same coefficient equations.

Clear the denominator of \(U\) to form \(W\). The four head values and the endpoint equation require \(\widehat P\) proportional modulo \((t-1)W\) to
\[
                         t^2\big((t-1)W'-(1+\sigma)W\big).
\]
The difference is of degree at most six, so the quotient by \((t-1)W\) is affine. Use its constant and linear coefficients to solve for that affine, then compare the coefficients of degrees two through five. The three residual equations have dilation degrees \(3,4,5\), after removing the common permitted factor \(\sigma-3\). Their first two pairwise resultants, with the degree-three equation, reduce modulo \(D(r)\) to \(\sigma\)-degrees \(12,15\). The forbidden factor \((\sigma-3)(\sigma-5)^3\) divides both exactly. The two quotients retain degrees \(8,11\) and are coprime at all six roots of \(D\) at both 1237 and 1361. This proves characteristic-zero nonvanishing of their second resultant: reduction modulo \(D(r)\) has only unit denominators there, and every fixed root \(r\) is integral at a place above either prime. No moving clock is reduced. Thus the constant case is impossible.

## 4. A later sixth dirty row has nonzero diagonal

If the proper clean follows at least six dirties, write \(p=x\prod_{i=1}^4(x-z_i)\). The same true grade-five cutoff makes its quadratic commutator zero on the first three live heads, hence everywhere in the principal array. Its \(A\)-images vanish through the fifth, and \(p(z_5)\ne0\). At the sixth, with diagonal \(\delta_6\), its commutator is
\[
 (z_6-z_5-\delta_6)A_{65}p(z_5)-\delta_6^2 p(z_6)=0 .
\]
If \(\delta_6=0\), then \(A_{65}=0\) as well. Use the four-dimensional genuine grade-six scalar space whose \(f/P\) values on the first four dirties are affine and \(f(0)=0\). Add the opposite affine head and clear the full literal \(K\). In this scenario their actual \(A\)-images vanish through all six dirties. If \(z_6\ne0\), the six primitive values have rank four by the double zero at zero and degree at most seven; the quadratic band can only supply three. If \(z_6=0\), the scalar rank is at least three, while the true \(P(0)\ne0\) and zero primitive there cut the upper rank to two. Both are impossible. Thus \(\delta_6\ne0\); if \(z_6\ne0\), then also \(A_{65}\ne0\) and \(z_6-z_5-\delta_6\ne0\) by the displayed identity.

## Replay

Both exact modes verify the fixed-root resultant exclusion, the real exceptional quartic, and the auxiliary polynomial identities. These are scoped necessary conditions, not a standalone Lean theorem or an unrestricted width-20 exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
