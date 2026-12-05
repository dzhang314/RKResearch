# With fifteen clocks, the sole three-target donor must be fourth or fifth

**Result.** In the [real fifteen-clock one-minimal-donor chart](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md), the minimal donor is one of the **last two compensated interior labels in reverse stage order**. In particular the third interior label is excluded, uniformly in all five unknown dirty clocks, their original coefficients, and all original reverse-pivot interlacings. The previous midpoint exclusion remains in force. This theorem does not cover tableaux with fewer than fifteen distinct abscissae.

Use unscaled **forward** clock values. Write \(G(X)\coloneqq\prod_{i=1}^3(X-g_i)\) for the monic Gauss cubic on the interval from zero to the minimal donor \(t\), and \(F(X)\coloneqq XD(X)\) for the fixed Lobatto marker. There are seven fixed labels, the three \(g_i\), and five dirty labels. Every original feature through grade six is constant on each fibre. The [pole theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-pole/README.md) supplies a true grade-five pure \(\mathbf h\), zero on all fixed nodes and proportional to \(F(g_i)/(g_i-r)\) on the Gauss nodes. Its real pole \(r\) never equals a Gauss node.

## Three measured polynomials have only one possible dirty residual

For any interior donor \(v\), let \(B_v\) be its nonzero compensated mass and \(T_{zv}\) its original pooled transfer to recipient clock \(z\), before normalization. The extracted order-six method integrates degree-five polynomials on \([0,v]\) with total factor \(B_v\). Let \(\mathbf d\coloneqq A\mathbf c-\mathbf c^{\odot2}/2\). The same order-six method kills the four true inputs \(C^k\mathbf d\), \(0\le k\le3\). As \(d_z\) is nonzero exactly at the five dirty labels, it follows that on these five labels
\[
                  T_{zv}=\rho_v b_z.                               \tag{1}
\]
Indeed the four rows \((z^k d_z)_z\) have rank four by Vandermonde, so their common kernel has a single fixed direction \((b_z)_z\), independent of \(v\). The scalars \(\rho_v\) may be zero; we never divide by them. Here \(b_z\) is a kernel coordinate, not an ordinary tableau output.

Choose the polynomial \(H\) of degree at most two with \(H(g_i)=G(r)F(g_i)/(g_i-r)\), and scale \(\mathbf h\) to match these three values. A denominator-free construction after division by the **monic** \(G(X)\) is
\[
 H(X)\coloneqq-F(X)\frac{G(X)-G(r)}{X-r}\pmod {G(X)} .
\]
Define three polynomials, all zero at the forward origin, by
\[
  f_1(X)\coloneqq XG(X),\qquad
  f_2(X)\coloneqq X^2G(X),\qquad
  f_3(X)\coloneqq H(X)-H(0)G(X)/G(0).                            \tag{2}
\]
Write \(\mathbf f(z)=(f_i(z))_{i=1}^3\) and \(J\mathbf f(z)=\int_0^z\mathbf f(y)\,dy\).
The first two polynomials vanish on the Gauss triple. The third equals the actual pure \(\mathbf h\) there; the extracted output separately annihilates \(\mathbf h\), including on its dirty fibres. Thus (1) and ordinary degree-five quadrature give a **single** three-vector \(\mathbf m\), the same for every donor, such that
\[
 B_v J\mathbf f(v)-\sum_{z\text{ fixed}}T_{zv}\mathbf f(z)
        =\rho_v\mathbf m .                                        \tag{3}
\]
Explicitly its first two components are \(\sum_{z\text{ dirty}}b_z f_i(z)\) and the third is \(\sum_{z\text{ dirty}}b_z(f_3(z)-h_z)\). This is why unknown dirty abscissae and unknown stage coefficients do not enter the final determinant.

## Use the last two actual compensated donors

At fifteen clocks each fixed numerical label has only its single compensated nonpivot stage and any localized pivot stages on that label. Every such pivot strictly precedes its first nonzero compensated output **in reverse order**, as established in the [two-Gauss chronology proof](../erk12-late-surplus-one-adjoint-two-gauss-exclusion/README.md#the-gauss-donor-has-already-spent-both-available-stages): the first localized second adjoint is earlier than any compensated interior and the first third-adjoint pivot on each of the initial two fixed labels is earlier than that label's score. The half-clock pivot is not fixed. The forward origin is the last compensated reverse score and the forward terminal is the first. Consequently any fixed recipient of a nonzero transfer must have its compensated stage strictly **later in reverse** than its donor; an earlier zero-weight pivot cannot reverse this implication.

Suppose the last two compensated interior labels in reverse order are \(v,w\), both nonminimal. Donor \(w\) has no later fixed recipient except the forward origin, and donor \(v\) has only \(w\) and the origin. Since all three polynomials (2) vanish at the origin, (3) implies the necessary equation
\[
               \det\big[J\mathbf f(v),\mathbf f(w),J\mathbf f(w)\big]=0. \tag{4}
\]
This requires only that \(B_v,B_w\ne0\). Even if some \(\rho\) or \(J\mathbf f(w)\) vanishes, all three columns still belong to \(\operatorname{span}\{\mathbf f(w),\mathbf m\}\).

But \(H\) also satisfies \(\int_0^t H=0\), the previous pole equation (the integral equals \(-tE_t(r)/18\)). At the good splitting prime \(10{,}000{,}019\), the script checks the univariate gcd of (4) and this pole polynomial for every choice of one of four nonmidpoint roots \(t\), with two different ordered roots \(v,w\) among the remaining four. All **48 gcds are one**. The pole polynomial retains degree two for each \(t\); its leading coefficient is a unit at the chosen place, so every characteristic-zero candidate pole is integral there. The fixed quintic has distinct roots, and \(G(0)=-t^3/20\) and the integration denominators are units. Thus no characteristic-zero candidate is lost to a collision, a pole at infinity or a bad normalization of \(H\). This rules out the simultaneous nonminimality of the last two donors. No actual dirty coordinate, effective coefficient, or tableau was specialized.

From this directory run `python3 ../../tools/verify-inputs-v1.py .` (shared verifier at `0a2ba11be6c558fc3bb2c641fe80586041818df7`), followed by `python3 check.py | diff -u check.expected.txt -`. The script uses exact finite-field polynomial arithmetic; this theorem is not a new native Lean certificate.
