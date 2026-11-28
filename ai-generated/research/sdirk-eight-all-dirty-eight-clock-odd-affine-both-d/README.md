# Odd-affine F, opposite doubled endpoints: both-D openings in the polynomial graph

Assume a strict ten-stage SDIRK method over a characteristic-zero field of ordinary order at least eight, all physical quadratic defects nonzero, and exactly eight different clocks, using the [all-dirty eight-clock frame](../sdirk-eight-all-dirty-eight-clock-rank/README.md). Both physical endpoint clocks are D and distinct. Each actual three-row end prefix contains both D labels. The reduced denominator \(\pi\) (equivalently \(M=P/(B D)\)) is assumed constant, so the singleton residual is polynomial. This packet excludes that chart over every characteristic-zero field; it does not exclude nonconstant \(M\), shared endpoint clocks, or a three-row end prefix seeing only one D.

## The endpoint parity and central-clock guards

Write the normalized diagonal-one centered endpoints as \(t=-h,h\), where \(h=m-1\ne0\) and \(2m=1/\gamma\). Both are D, so \(q=L_3-f L_4\), \(f=F/B\), vanishes at both. The odd/even parity of \(L_3,L_4\) and \(L_4(h)\ne0\) give \(f(0)=0\), even without the present constant-denominator assumption. Thus a constant nonzero \(F\) could not give these endpoints, and for the nonzero affine chart write
\[
      f(t)=\sigma t,\qquad
      \sigma=\frac{h^2-3m^2/5}{L_4(h)}\ne0,\qquad
      R=\frac{6m^2}7+\frac1{\sigma}-h^2 .
\]
Then \(D(t)=t^2-h^2\) and \(N=q/D=-\sigma t(t^2-R)\). Both values \(R=0\) and \(R=h^2\) are retained if they occur; neither a simple projection nor splitting of the unused quadratic is assumed.

In either orientation the other D close to the actual opening has offset \(2h\) from the first normalized clock \(1\). If that D is third in a literal arithmetic opening, the second offset is \(h\), placing it at centered \(0\). The second label would be S by literal distinctness, but \(q(0)=0\) prohibits an S there, since a singleton has \(P\ne0\) and nonzero residual \(Q/P\). **Arithmetic with the other D third is impossible even for nonconstant \(M\).**

The remaining opening has either the other D second in arithmetic (A2), or the other D second or third in a genuine star. The A2 local S is at centered \(s_{\mathrm A}=3h\) with defect \(g_{\mathrm A}=q_{\mathrm{tap}}(2h)/2\); the star local S is at \(s_{\mathrm S}=2-3h\) with defect \(g_{\mathrm S}=\kappa(2h)/2\). Here
\[
 \kappa(x)=1+2x-x^2,\quad
 q_{\mathrm{tap}}(x)=1+4x-4x^2+\frac{4x^2(3x-2)}{-2+x+4x^2-x^3}
\]
is the true arithmetic third-defect ratio. In every allowed law the other D read has identical defect \(d=\kappa(2h)/2\), since at a star its two later defects coincide. At the actual front the S clock is \(s_f\) equal to the appropriate local value; in the actual rear the corresponding original centered S clock is \(s_r\) equal to the negative of that local value. Both physical star roles are retained.

## Paid graph, paired products, and actual fourth

For constant \(M\ne0\), write the original singleton residual polynomial as \(G(t)=K t(t^2-R)\). Its scale \(K\ne0\) is uniquely fixed by the front S reading \(G(s_f)=g_f\). Both \(s_f,s_r\) avoid the zeros of \(N\), so if \(g_r\) is the rear normalized S defect, the true mirror scale is \(\lambda=G(s_r)/g_r\ne0\). These are actual S constraints; no formula \(g=G(t)\) is imposed at a D.

All four D physical copies occur in the two end triples. At \(-h\) its defects are \(1/2,\lambda d\), and at \(h\) they are \(d,\lambda/2\). Thus their paired product gives
\[
 B\lambda=-2L_4(h)/d .
\]
The copy differences are nonzero. The quadratic \(A_2\) is then uniquely determined by
\[
 A_2(-h)=-B(1/2+\lambda d),\quad
 A_2(h)=-B(d+\lambda/2),\quad
 A_2(s_f)=L_4(s_f)/g_f-Bg_f .
\]
At the actual rear S, \(U=0\) gives \(A_2(s_r)=L_4(s_r)/(\lambda g_r)-B\lambda g_r\). Add the [uniform paid coefficient trace](../sdirk-eight-all-dirty-uniform-trace/README.md), using \(D_3=D M+\sigma t A_2\). Since \(D M\) is even, its odd coefficients are \(d_1=\sigma a_0,d_3=\sigma a_2\). Every equation is now rational in the one parameter \(h\), with audited denominator factors supported by true phase, interpolation, label and pair guards. Orientation by the genuine mirror reduces mixed laws to A2 at the front and star at the rear; the two same-law cases use their true reflected copies. The common guarded projections have degree 10 for A2/A2, zero for A2/star, and 4 for star/star.

At a retained \(h\), the actual fourth clock must be S because both end triples already exhaust the four physical D copies. Let \(T_2\) interpolate the three actual front defects, including the D reads. For the actual vector \(\mathbf g-T_2(\mathbf t)\), the [ordinary primitive congruence](../clock-localized-tail/tied-stage-floor/EXACT-PREFIX-DIAGONAL-RECONSTRUCTION.md) gives \(-JT_2+\mathbf g Q_{\rm aff}\) after applying \(A\), for an affine \(Q_{\rm aff}\) determined by the first two physical rows. Its third paid equality is checked. Here \(JT_2\) starts at \(-m\). The literal fourth row has only its diagonal acting on this zero-prefix vector, hence
\[
       (Q_{\rm aff}(t)-1)G(t)-(JT_2-T_2)(t)=0 .
\]
No division by \(Q_{\rm aff}(t)-1\) is used. Simultaneously its new S clock is a root of \(L_4-G(A_2+BG)\), after removal of the two already consumed S factors at \(s_f,s_r\) in the finite coefficient field. The replay evaluates the fourth and nodal polynomials in the exact quotient field of every irreducible retained \(h\) factor; a unit gcd there excludes roots over every further extension. Both physical star front orders are checked. The fourth gcd is a unit before any fourth guard stripping in both the degree-ten and degree-four coefficient fields.

Run **SYMPY_GROUND_TYPES=flint python check_polynomial_double_opens.py** (SymPy 1.14 and Python-FLINT 0.8). All operations are exact rationals or finite algebraic coefficient-field operations. This is a scoped source proof and exact replay, not a complete Lean theorem or a general stage-floor change.
