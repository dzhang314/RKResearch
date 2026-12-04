# A mixed-tree order-twelve obstruction for the one-pole Heun prefix

This rules out order twelve in the stated one-pole continuation of the verified Heun prefix. It allows every nonzero \(q_2\) of degree at most two, and applies whether the higher adjoints are aligned cubics, unaligned, or unspecified. In particular, the new order-eleven aligned tableau cannot be repaired to order twelve by retuning its late clocks and coefficients within this chart. No bound for arbitrary 19-stage methods follows.

## Hypotheses

Retain the three Heun rows and the literal five early honest rows of the pinned [reverse-cofactor construction](https://github.com/dzhang314/RKResearch/tree/fdfc87e532ae06d62c6e721142662514f7fd5043/ai-generated/research/erk12-f3-heun-reverse-cofactor-order10). The early affine tap \(q\) is arbitrary, and any guarded real embedding of the exact prefix fields is allowed. There are thirteen distinct honest clocks with product \(H\); chronologically all honest rows follow the one rough row and precede the mirror, with no other raw rows. They avoid \(0,1,r\) and the Jacobi roots. Retain the same rough/mirror and retained-stage attachment, with \(a=19/35\), and the raw first marked adjoint
\[
 (\boldsymbol\lambda^\top T)B-\boldsymbol\lambda^\top T^2/2
      =-a\boldsymbol\nu^\top.                                       \tag{1}
\]
The true honest size-five primitive errors are \(\mathbf Z_u=\mathcal W F_u\), with zero retained errors, where
\[
 \mathcal W(T)=J_5(T)/(T-r),\qquad \deg F_u\le2.
\]
The scalar weights integrate through degree eleven. At the honest clocks, for a nonzero \(c_*\), assume
\[
 \lambda_i=-\frac{c_*(T_i-r)d(T_i)}{T_i J_5(T_i)H'(T_i)},\qquad
 \nu_i=\frac{c_*(T_i-r)}{H'(T_i)},\qquad
 d(T)=T(T-r)q_2(T),\qquad \deg q_2\le2.                           \tag{2}
\]
Here \(d\) is coprime to \(J_5\); the raw \(\lambda,\nu\) at the rough stage and the \(\nu\) at retention are zero. The zero \(q_2\) is already impossible under these hypotheses, since then \(d=0\) is not coprime to the nonconstant \(J_5\). Nonzero constants are covered separately below. Coincident Jacobi clocks and other early prefixes are outside the claim.

## What the mixed \(5+6\) roots force

Suppose the tableau has order twelve. Let \(\boldsymbol\Psi_t=(t!/|t|)\boldsymbol\Phi_t(A)\) and let \(\mathbf E_t\) be the actual size-six primitive error on honest and retained stages, extended by zero at the rough coordinate in the pairings below.

First, the rough and mirror primitives agree on each actual input through size nine. One can see this without any assumption on \(D_2,D_3\) or \(\boldsymbol\nu^\top B\). For each \(|w|\le10\) for which the needed conditions fit, apply the first reflected mark to its primitive. Combining (1), scalar integration in the two orders, and the literal mirror and retention terms yields
\[
 \mathbf b^\top T(A\boldsymbol\Psi_w-X^{|w|}/|w|)
 =\tfrac12\mathbf b^\top T^2(\boldsymbol\Psi_w-X^{|w|-1})
    +\tfrac{a^2}{2}\bigl(\Psi_w(\mathrm{mirror})-\Psi_w(\mathrm{rough})\bigr).
\]
The two elementary error pairings vanish by adding leaves to the corresponding original roots and expanding \(T=1-X\); their maximum order is \(|w|+2\). For \(w=[s]\) this implies \(\boldsymbol\nu^\top\mathbf S_s=0\) when \(|s|\le9\), since the profile difference in this unary extension is \(-|s|\boldsymbol\nu^\top\mathbf S_s\).

For \(|t|=6\) the original root with child \(t\) and at most five leaves therefore gives
\[
       (\boldsymbol\lambda^\top T^j)\mathbf E_t=0\qquad(0\le j\le5).
                                                                    \tag{3}
\]
The auxiliary conditions \(\boldsymbol\nu^\top\mathbf E_t=0\) and \(\boldsymbol\nu^\top T\mathbf E_t=0\) follow from \(\boldsymbol\nu^\top\mathbf S_s=0\) for \(s=[t]\) and \(s\) with children \(t,\bullet\), respectively. Indeed the nonpolynomial term on honest coordinates is a multiple of \(\mathbf E_t\) or \(X\mathbf E_t\). All decoder and ideal terms are scalar polynomials of degree at most seven, and \(\boldsymbol\nu\) annihilates these by its degree-one barycentric numerator in (2).

For \(|u|=5\), take the original size-twelve root with children \(u,t\), whose normalized profile is \(30(A\boldsymbol\Psi_u)\odot(A\boldsymbol\Psi_t)\). Its pure term and both terms with a single error are paid by the scalar quadrature and the two original roots obtained by replacing one child by the same number of leaves. The rough pair cancels and \(\mathbf Z_u\) is zero at retention. Its remaining term is therefore
\[
 0=\boldsymbol\lambda^\top(\mathbf Z_u\odot\mathbf E_t)
   =-\bigl(\boldsymbol\nu^\top q_2(T)F_u(T)\bigr)\mathbf E_t.           \tag{4}
\]
The actual \(F_u\) span all degree-at-most-two polynomials for every inherited tap \(q\). The replay verifies this by evaluating \(F_u\) at the first three honest clocks, and finding two coprime affine minors for the original size-five columns \((0,2,5)\) and \((0,2,7)\). If \(q_2\) is linear, \(1\) and \(q_2\) times these polynomials span degrees through three. If \(q_2\) is quadratic, adjoining \(1,T\) spans degrees through four. For nonconstant \(q_2\) it follows that
\[
        (\boldsymbol\nu^\top T^j)\mathbf E_t=0\qquad(0\le j\le3).
                                                                    \tag{5}
\]

For nonzero constant \(q_2\), (4) instead pays \(\boldsymbol\nu^\top T^j\) through \(j=2\).

## Nonconstant \(q_2\): an early coefficient that cannot vanish

Choose the five earliest honest clocks and any sixth honest clock, with product \(H_s\). Let \(H_\ell\) have the other seven honest roots. For either \(L=1\) or \(L=T\), choose
\[
 P_4\coloneqq[LH_\ell/d\bmod J_5],\qquad
 Q_3\coloneqq(P_4d-LH_\ell)/J_5.                                    \tag{6}
\]
The degrees are at most four and three: the numerator in the second quotient is divisible by \(J_5\) and has degree at most eight. By (3) and (5), the row \(\boldsymbol\lambda^\top T P_4+\boldsymbol\nu^\top Q_3\) annihilates \(\mathbf E_t\). It is zero on the rough and retained coordinates and on the seven late honest clocks. On a root \(T_i\) of \(H_s\), substituting (2) and (6) gives exactly
\[
    -\frac{c_* L(T_i)}{\mathcal W(T_i)H_s'(T_i)}.
\]
Thus the fifth divided differences of the six values \(E_{t,i}/\mathcal W(T_i)\) and of those values multiplied by \(T_i\) both vanish. The first forces their interpolation polynomial to have degree at most four. The second forces degree at most three. In particular the first five honest values have zero quartic coefficient.

This is false for the original size-six bush. Its compensated input is obtained from the literal pure profile \(X^5\). The replay applies the five actual prefix primitives to that profile, and computes the quartic coefficient of their error values divided by \(\mathcal W\). Its affine coefficient in the free tap is zero after forming the divided difference, and its constant coefficient is nonzero in the exact sextic–cubic field, hence in every real embedding. This excludes both nonconstant degrees.

## Constant \(q_2\): the sixth physical row

Now \(d=T(T-r)q_2\) has degree two. In (6) take only \(L=1\): \(P_4d-H_\ell\) has degree at most seven, so \(Q_3\) in fact has degree at most two. The already-paid three \(\nu\) moments therefore suffice. The same pairing gives zero fifth divided difference on the first six honest clocks. In other words, for each original size-six \(t\), the cofactor value at the sixth honest clock \(s\) must equal its quartic extrapolation from the first five. This time use the **sixth physical honest clock**, not an arbitrary later label.

The row at \(s\) has only the rough donor and the first five honest donors. Their six lower primitive input columns are independent. Hence the literal next row is the unique solution prescribed by the lower primitives at \(s\); its coefficients are affine in the inherited tap \(q\), with denominator \(s-r\). Let \(F_t^{(5)}\) be the interpolation polynomial of degree at most four for the first five honest primitive errors divided by \(\mathcal W\), and let \(H_5\) have those five honest roots. The required extrapolation is equivalent to
\[
 \eta_t(s)\coloneqq
 \frac{(s-r)E_t(s)-J_5(s) F_t^{(5)}(s)}{H_5(s)}=0.                    \tag{7}
\]
Here \(E_t(s)\) in the numerator is computed using the literal next row just determined. Each of the three denominators \(s-r,J_5(s),H_5(s)\) used in this equivalence is nonzero by the scope. The replay constructs (7) as an exact polynomial quotient; the five factors divide because the previous rows obey the same lower prescriptions. For literal size-six columns 0 and 7, the \(\eta_t\) have degree four and the coefficients of \(q\) vanish identically.

In the exact sextic–cubic field reduce at \(167\) with \(y=70\) and fifth clock \(=117\). The replay checks both monic defining equations and every rational denominator used in reducing the coefficients. Thus the coefficient reduction is a homomorphism on the relevant localized subring, not a homomorphism from the whole number field. The descending coefficient lists are \([-20,63,-6,-63,39]\) and \([20,40,-22,-42,63]\), both retaining degree four. Their resultant modulo \(167\) is \(128\). The characteristic-zero resultant is therefore nonzero. This excludes any common root of the two actual extrapolation equations, in every guarded real embedding, and finishes the constant case.

## Exact replay

Run with Python 3 and SymPy:

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
python3 -B replay.py | cmp - replay.expected.txt
~~~

The prefix files are hash-checked, and the pinned order-ten packet may be supplied as the sole argument if not adjacent. This is exact arithmetic and a proof of the stated continuation exclusion, not a Lean formalization or a change in an unrestricted stage-count bound.
