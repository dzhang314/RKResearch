# Odd-affine F, opposite doubled endpoints: mixed openings with linear denominator

Assume a strict ten-stage SDIRK method over a characteristic-zero field, ordinary order at least eight, all physical quadratic defects nonzero, and exactly eight distinct clocks. Both physical endpoints are different D labels, and exactly one literal three-row end prefix sees both D labels. Here the reduced denominator \(M\) has degree one; the [constant-denominator companion](../sdirk-eight-all-dirty-eight-clock-odd-affine-mixed-polynomial/README.md) covers the other option. This packet excludes the mixed \((2,1)/(1,2)\) count. It does not exclude balanced or shared-endpoint counts.

Use the [opposite D ingress](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md): endpoints \(-h,h\) with \(h=m-1\ne0\), and \(F\ne0\) makes \(f=F/B\) an odd affine polynomial, \(f=\sigma t\). The true D factor is \(D=t^2-h^2\) and
\[
 \sigma=\frac{h^2-3m^2/5}{L_4(h)},\quad
 R=6m^2/7+1/\sigma-h^2,\quad N=(L_3-fL_4)/D=-\sigma t(t^2-R).
\]
Orient by the true weighted mirror so the front sees both D. Its other-D-third arithmetic phase would force a singleton at the zero of \(q=L_3-fL_4\) at centered \(0\); this is impossible. Therefore the two possible front laws are A2 or star, with known D defects \(1/2,d=\kappa(2h)/2\ne0\) at \(-h,h\), and S data \((s,g)=(3h,q_{\rm tap}(2h)/2)\) or \((2-3h,d)\). The two actual star orders share these observations. The rear sees only its own D at \(h\), with normalized defect \(1/2\), and then two S. All scalar formulas use the actual phases
\[
 \kappa(v)=1+2v-v^2,\quad D_0(v)=-2+v+4v^2-v^3,\quad
 C(v)=4v^3-12v^2+3v+2,\quad q_{\rm tap}(v)=-\kappa(v)C(v)/D_0(v).
\]

Set \(J=B\lambda=-2L_4(h)/d\ne0\) by the genuine pair at \(h\), with \(\lambda\ne0\) the true mirror scale. Put \(\bar A=\lambda A_2,\ \bar M=\lambda M\). The known front readings give \(\bar A=A_0+\lambda A_1\) as a quadratic in \(t\), interpolating
\[
 \bar A(-h)=2\lambda L_4(h)-J/2,\quad
 \bar A(h)=-J(d+\lambda/2),\quad
 \bar A(s)=\lambda L_4(s)/g-Jg.
\]
The absent second copy at \(-h\) is not assumed measured, but its genuine quadratic product with \(1/2\) gives its residual \(\lambda d\). Thus the real D copy guards are \(2d-\lambda\ne0\) and \(2d\lambda-1\ne0\). The scaled [uniform paid coefficient trace](../sdirk-eight-all-dirty-uniform-trace/README.md) is linear in \(\bar A,\bar M\): indeed \(\lambda D_3=D\bar M+\sigma t\bar A\) gives
\[
   \bar d_1=-h^2\bar M'+\sigma\bar a_0,\qquad
   \bar d_3=\bar M'+\sigma\bar a_2.
\]
Neither \(\bar M(-h)\ne0\) nor \(\bar M(h)\ne0\) is assumed. Genuine coprimality only requires \(\bar M(0)\ne0\) and \(\bar M(0)^2-R(\bar M')^2\ne0\), while the degree-one condition requires \(\bar M'\ne0\). Those formulas remain valid with repeated \(q\) roots.

## Rear true star: exact affine pair and quadratic remainder

Let the two actual rear singleton clocks be \(t_1=h-v,\ t_2=h-2+v\), with fixed sum \(S=2(h-1)\) and unknown product \(p\). Their genuine residuals are both \(k=\lambda\kappa(v)/2\ne0\). In this star the level satisfies
\[
       \kappa(v)=2-(h-1)^2+p=:\kappa.
\]
The polynomial \(N-kM\) has roots \(t_1,t_2\), and its remaining root is \(-S\) because it is cubic with zero quadratic coefficient. Comparing its constant and linear coefficients gives
\[
  \kappa\bar M(0)=2\sigma pS,\qquad
  \kappa\bar M'=2\sigma(R-S^2+p).
\]
The known front singleton then fixes the scale without division by a variable coefficient: \(\Lambda=\kappa\lambda\) is \((\kappa\bar M)(s)/(N(s)/g)\). It is affine in \(p\), as is \(\kappa\bar A=\kappa A_0+\Lambda A_1\). In particular \(k=\Lambda/2\). The scaled trace times \(\kappa\) is an exact affine row in \(p\). The paid U equation at each rear S is \(\lambda L_4-\bar A k-Jk^2=0\); multiply by \(\kappa\) and cancel the genuine nonzero \(\Lambda\) to get
\[
                 L_4-\tfrac12 \kappa\bar A
                                     -\tfrac14 J\kappa\Lambda=0.
\]
Its remainder modulo \(t^2-St+p\) must vanish. The linear coefficient is affine in \(p\), and the constant coefficient is quadratic in \(p\). Those two necessary rows hold without choosing a star order or splitting the pair over any smaller field.

The determinant of the trace row and affine linear remainder row is nonzero in each front role. Guarded exact denominator clearing leaves a single irreducible \(h\) factor of degree 26 (A2) or 20 (star). In each exact quotient field all three rows have degrees \(1,1,2\) and joint unit gcd before removing any \(p\)-guards. The computation does not divide by a possibly zero linear coefficient; two zero affine rows with nonzero quadratic would still be checked in the exact joint gcd.

## Rear true arithmetic: polynomial scale and degree-five trace

Let \(t_1=h-v,\ t_2=h-2v\) be the original rear S labels and \(N_i=N(t_i)\). Their normalized defects are \(\kappa(v)/2\) and \(-\kappa(v)C(v)/(2D_0(v))\). Multiplying their two linear interpolation reads for \(\bar M\) gives
\[
 M^\#(t)=\frac{\kappa(v) C(v)}{2}\bar M(t)
       =\frac{C(v)N_1(t-t_2)+D_0(v)N_2(t-t_1)}{v}.
\]
The numerator has an exact polynomial factor \(v\); canceling it on an actual opening is valid since \(v\ne0\). The slope and intercept of \(M^\#\) have \(v\) degree at most five. Put \(Z=\kappa C/2\), \(\Lambda=Z\lambda=M^\#(s)/(N(s)/g)\), and \(A^\#=Z\bar A=Z A_0+\Lambda A_1\). The scaled trace with \(M^\#,A^\#\) has degree five in \(v\), and its leading coefficient is not presumed always nonzero.

The two actual rear U tests simplify to the polynomial rows
\[
 U_1=C L_4(t_1)-A^\#(t_1)-J\Lambda\kappa/2,\qquad
 U_2=D_0^2 L_4(t_2)+D_0 A^\#(t_2)-J\Lambda\kappa C/2 .
\]
These are obtained by substituting the actual g values and clearing only \(\lambda,\ \kappa,\ C,\ D_0\), all true nonzero factors. The test also keeps both physical D copy differences, the slope and common-root guards, and all actual S clock differences. It does not strip any factor for cancellation of a grouped pure mass.

Split the \(h\) projection exactly:
- **Leading-loss \(h\).** The exact numerator of the trace leading coefficient, after only true \(h\) guards are removed, gives one degree-19 field for front A2 and one degree-16 field for front star. The full specialized trace drops to degree four in both. The simultaneous gcd with both true U rows is already a unit.
- **Regular \(h\).** Compute the exact multiplication norms of \(U_1,U_2\) modulo the trace. The quotient dimension is five since the leading coefficient is a true unit on this branch. Pseudo-remainders scale multiplication columns only by powers of this leading coefficient and bounded supported denominator factors. The symbolic determinant uses exact fraction-free elimination before specialization. Thus a common root over any extension forces both determinant polynomials to vanish even when an intermediate pivot drops. Their guarded \(h\) gcd has one degree-21 factor for front A2 and one degree-19 factor for front star. These projections are only necessary; the replay then takes the actual simultaneous \(v\) gcd in each exact coefficient field. Its sole root in either case is \(v=0\), rejected by the clock guard.

All accepted polynomial divisions are exact and all rational-function denominators are audited against true phase, role or regular-branch factors. The specialized tests retain any exact rank drops, rather than assuming a nonzero affine or norm coefficient at a possible actual root.

Run **SYMPY_GROUND_TYPES=flint python check_linear_star.py** and **SYMPY_GROUND_TYPES=flint python check_linear_arithmetic.py** (SymPy 1.14 and Python-FLINT 0.8). Together with the [constant-denominator mixed proof](../sdirk-eight-all-dirty-eight-clock-odd-affine-mixed-polynomial/README.md) and both-D opens exclusions, **opposite distinct D endpoints now force both actual end triples to have one D each**, for either denominator degree. This is a scoped source proof with exact algebraic replays, not an end-to-end Lean theorem or a general stage-floor increase.
