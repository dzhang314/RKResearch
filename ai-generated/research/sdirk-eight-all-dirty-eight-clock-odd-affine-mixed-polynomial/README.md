# Odd-affine F, opposite doubled endpoints: mixed openings with constant denominator

Assume a strict ten-stage SDIRK method over any characteristic-zero field, ordinary order at least eight, all physical quadratic defects nonzero, and exactly eight distinct clocks. The distinct endpoints \(-h,h\) are both D, and precisely one literal three-row end prefix sees both D labels. The reduced denominator \(M=P/(BD)\) is constant. This packet excludes this **mixed \((2,1)/(1,2)\)** end count, leaving nonconstant \(M\), shared endpoint clocks, and balanced \((1,1)\) outside its claim.

By the [opposite doubled-endpoint frame](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md), \(h=m-1\ne0\) and for \(F\ne0\)
\[
 f(t)=F(t)/B=\sigma t,\quad
 \sigma=\frac{h^2-3m^2/5}{L_4(h)},\quad
 R=\frac67m^2+\frac1\sigma-h^2,\quad
 D=t^2-h^2,\quad N=-\sigma t(t^2-R).
\]
No simple-root condition is made on \(q=L_3-fL_4\). The genuine weighted mirror orients the chart so the two-D end is front. Its arithmetic other-D-third phase is impossible, since the intermediate singleton would be centered zero and \(q(0)=0\). Its remaining phase is A2 (other D second in arithmetic) or star. The front has measured D defects \(1/2,d\) at \(-h,h\), where \(d=\kappa(2h)/2\ne0\), and S at \((s,g)=(3h,q_{\rm tap}(2h)/2)\) in A2 or \((2-3h,d)\) in star. The star order has no effect on the measured aggregates here; both orders give the same three readings. The actual rear sees just its first D \(h\), with mirror-normalized defect \(1/2\) there and both later labels S.

Let \(G(t)=K t(t^2-R)\) be the singleton residual, \(K=g/[s(s^2-R)]\ne0\) fixed by the true front S. The actual two copies at \(h\) give \(J=B\lambda=-2L_4(h)/d\), where \(\lambda\ne0\) is the true mirror scale converting normalized rear defects to original defects. This uses only the paid common product at that one D, not an invented second observation at \(-h\). Set \(\bar A=\lambda A_2\). The three front readings give
\[
 \bar A(-h)=2\lambda L_4(h)-J/2,\quad
 \bar A(h)=-J(d+\lambda/2),\quad
 \bar A(s)=\lambda L_4(s)/g-Jg .
\]
Thus \(\bar A=A_0+\lambda A_1\) for known quadratic polynomials in \(t\). The d-copy difference \(d-\lambda/2\ne0\) is kept. For the [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md), since \(DM\) is even the scaled coefficient identities are \(\bar d_1=\sigma\bar a_0,\ \bar d_3=\sigma\bar a_2\). The scaled trace is consequently one affine row \(T_0(h)+\lambda T_1(h)=0\).

## Rear star: a quadratic pair and three univariate rows

Let the true rear star gap be \(v\), so the two original centered S labels are \(t_1=h-v,\ t_2=h-2+v\). Their actual residuals agree by the star phase. Since \(G\) is cubic odd and the labels differ,
\[
 t_1^2+t_1t_2+t_2^2=R .
\]
Write \(a=h-1,\ \delta=R-3a^2,\ p=4a^2-R\). Then \((v-1)^2=\delta\), the S pair is the root pair of \(P_2(t)=t^2-2at+p\), and its common genuine defect is \(G_*=-2K a p\). The star's observed \(\kappa(v)=2-\delta\) determines the actual nonzero scale \(\lambda=2 G_* /(2-\delta)\). The paid true guards include \(\delta,\delta-1,2-\delta,a,p\ne0\), the unequal pair at \(h\), and \(P_2(-h)P_2(h)P_2(s)\ne0\) by label roles. Thus no assumption about splitting \(P_2\) or a chosen sign for the actual star gap is used.

The two actual U reads require the remainder of \(\lambda L_4-G_*\bar A-J G_*^2\) modulo \(P_2\) to vanish, because both roots are actual distinct readings. This gives its constant and linear coefficients. Their exact joint gcd with the scaled trace, after stripping only actual nonzero guards, is a unit. The guarded degrees of the three rows are respectively \((23,20,16)\) when the front is A2 and \((20,17,13)\) when the front is star.

## Rear true arithmetic: a guard-leading cubic and exact algebraic fibres

The two scaled trace coefficient numerators have unit gcd after removing only necessary front guards, for either front law. Thus the case \(T_1=0\) forces impossible rank zero, and \(T_0=0\) would force zero scale. On the true chart \(\lambda=-T_0/T_1\) with both factors nonzero. Let the rear arithmetic gap be \(v\), with \(t_1=h-v,\ t_2=h-2v\). In terms of
\[
 \kappa(v)=1+2v-v^2,\quad D_0(v)=-2+v+4v^2-v^3,\quad
 C(v)=4v^3-12v^2+3v+2,\quad q_{\rm tap}=-\kappa C/D_0,
\]
the two graph reads become
\[
 H_1=2T_1 G(t_1)+T_0\kappa(v)=0,\qquad
 H_2=2T_1 G(t_2)D_0(v)-T_0\kappa(v)C(v)=0 .
\]
The first has exact degree three in \(v\) with nonzero leading coefficient \(-2T_1K\). No true fibre loses that leading degree.

For each S the scaled U equation is \(\lambda L_4-\bar A G-J G^2=0\). After multiplying by \(T_1\) and substituting the trace scale, let
\[
 U_*=-T_0 L_4-(T_1 A_0-T_0 A_1)G-J T_1 G^2 .
\]
The forced front S root \(s\) is divided out exactly. Both rear S are different physical labels, so \(U_* /(t-s)\) still vanishes at \(t_1,t_2\). Compute the norm of \(H_2\) and both evaluated nodal equations in the cubic quotient by \(H_1\). Denominators are supported by true phase and role guards; the detached trace coefficient and copy-difference guards are also kept. The pseudo-remainder implementation only scales quotient multiplication columns by powers of the leading cubic coefficient, which is a true unit at every specialization, so it does not assume any intermediate leading coefficient survives.

After removing only actual nonzero \(h\) guard factors, the three norm projections have common degree 20 for front A2 and degree 18 for front star, both a single irreducible factor. These alone are necessary projections, not a proof of simultaneous existence. The replay evaluates **all** rear polynomials in each exact coefficient quotient and takes their common \(v\) gcd. In both fibres the sole root is \(v=0\), which is forbidden by literal arithmetic clock distinctness. There is no further possible \(v\) root in an algebraic extension.

Run **SYMPY_GROUND_TYPES=flint python check_mixed_star.py** and **SYMPY_GROUND_TYPES=flint python check_mixed_arithmetic.py** (SymPy 1.14, Python-FLINT 0.8). The proof covers arbitrary characteristic-zero fields, including signed weights, and does not require a real embedding. The constant-M assumption is part of the claim; this result does not remove possible canceled double aggregates in the separate linear-M chart by inference. It is an exact source proof and replay, not an end-to-end Lean theorem or general stage-floor increase.
