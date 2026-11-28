# Opposite doubled endpoints, arithmetic/arithmetic: constant denominator

Assume a strict ten-stage SDIRK method over a characteristic-zero field of ordinary order at least eight, all literal quadratic defects nonzero, and exactly eight distinct physical clock labels. The two endpoints are the two different D labels \(\pm h\) in centered diagonal-one coordinates, and each literal end triple sees just its initial D and two S in the genuine arithmetic phase. This packet excludes constant \(M\), with both equal and different physical end gaps. The linear graph is not part of this proof.

Use the [odd-affine opposite ingress](../sdirk-eight-all-dirty-eight-clock-odd-affine-both-d/README.md). Let
\[
m=1+h,\qquad L=L_4(h),\quad b=h^2-3m^2/5,\quad
R_b=(6m^2/7-h^2)b+L,\quad n(t)=t(bt^2-R_b).
\]
Then \(h,m,b,L\ne0\), \(f=F/B=(b/L)t\), \(N=-n/L\). With constant \(M\ne0\) the singleton residual is the odd cubic \(G=K n\), for a nonzero scalar \(K\). Neither \(R_b=0\) nor \(R_b=bh^2\) is excluded by assumption; actual S labels are not roots of \(n\).

The front S clocks are \(x_u=-h+u,\ y_u=-h+2u\), and the rear S clocks are \(-x_v=h-v,\ -y_v=h-2v\), with exact gaps \(u,v\ne0\). Their normalized defects are \(\kappa(w)/2,-\kappa(w)C(w)/(2D_0(w))\) in the respective orientation, where
\[
\kappa(w)=1+2w-w^2,\quad D_0(w)=-2+w+4w^2-w^3,\quad
C(w)=4w^3-12w^2+3w+2 .
\]
All two-end physical labels in these roles are literally distinct, except for the not-yet-observed D copies in the interior. The graph ratio imposes, at both true gaps,
\[
          \Phi(w)=\frac{D_0(w)n(y_w)+C(w)n(x_w)}{w}=0 .
\]
The cancellation of \(w\) is exact, and the nominal degree-five coefficient is \(-4b\ne0\). True guards include \(w,3w-2,D_0(w),\kappa(w),C(w)\ne0\), all four nonzero S graph numerators, and genuine label differences.

## Equal gap: affine odd fit and a degree-stable good place

If \(u=v\), the observed S pairs reflect and the odd graph forces \(\lambda=-1\) for the true mirror scale. The outer D defects are then \(1/2,-1/2\). At both reflected D and S readings the even part of \(A_2\) vanishes by the actual U equations, so it vanishes identically: an actual S has a different squared clock from \(h^2\). Write \(A_2=\alpha t\); the front outer D observation gives \(B=4L+2h\alpha\). At \(x_u,y_u\), with respective defects \(g_i\), the U row is
\[
L_4(t_i)-4L g_i^2=\alpha\,g_i(t_i+2h g_i).
\]
This is affine in \(\alpha\); its two-row compatibility determinant is necessary even if the slope coefficients vanish. After true guards its bidegree in \((h,u)\) is \((5,8)\), while the graph quintic has bidegree \((5,5)\). Their full nominal resultant in \(u\), guarded only in \(h\), has degree 59. Its irreducible degree-three factor has an exact singleton \(u\)-fibre violating \(x_u+y_u\ne0\), which would repeat an observed S across the two literal end triples.

For the remaining irreducible degree-56 \(h\) factor, use one **simple good place** at prime 37 with \(h\) reducing to 23. Its \(h\) polynomial keeps full degree and its displayed root is simple; this gives an embedding of the abstract characteristic-zero coefficient field into an algebraic closure of the 37-adic field. Any possible algebraic extensions used by the actual stages may be embedded above that place. The raw graph polynomial remains degree-five with unit leading coefficient, so any exact \(u\) is integral there. The two finite reductions of the necessary graph and compatibility polynomials have joint *linear* gcd, forcing \(u\) to reduce to 18. All original phase, clock, graph and \(h\) guards at that sole residue are explicitly units; the certificate never drops a potentially invalid-looking mod-37 root. The first affine slope coefficient is a unit, so it fixes integral \(\alpha\); the recovered \(B\) and \(B+4L\) are units. Thus all needed coefficients of the paid fourth row, cubic graph and nodal polynomial are integral. This argument is not a no-rational-roots claim about a finite field.

The actual fourth is either one of the two unused D copies or an unobserved S. At a D its residual is the actual second U root, \(-2L/B\) at \(-h\) or \(2L/B\) at \(h\), distinct from the outer read. At a new S it is \(G(t)\). Let \(T_2\) interpolate the literal first three defects and \(JT_2\) start at \(-m\). The actual prefix integration of \(\mathbf g-T_2(\mathbf t)\) gives \(-JT_2+\mathbf g Q_{\rm aff}\) with \(Q_{\rm aff}\) affine, paid by the first two reads and checked at the third. The actual fourth diagonal requires
\[
          (Q_{\rm aff}(t)-1)g_4-(JT_2-T_2)(t)=0.
\]
The two D errors reduce to the nonzero values 4 and 2. For S, the nodal polynomial \(L_4-G(A_2+BG)\) has unit leading coefficient because both \(B,K\) are units. The four known S factors at \(\pm x_u,\pm y_u\) are monic with integral coefficients; the quotient is a unit-leading quadratic for the two remaining S. Thus any actual fourth S is integral and its reduction must be a root of that quadratic and the actual fourth polynomial with \(g_4=G(t)\). These have unit gcd over the residue field, which rules out roots in every residue extension. This proves all characteristic-zero embeddings in the remaining coefficient factor impossible.

## Different gaps: nested exact nominal resultants

Let \(X=K A_2\), \(J=BK^2\). The S U equation is \(L_4=n(X+Jn)\), and the scalar scaled defects \(g/K\) at the observed front triple \(-h,x_u,y_u\) are, respectively,
\[
                 n(x_u)/\kappa(u),\quad n(x_u),\quad n(y_u) .
\]
The first equality follows from the actual \(1/2\) and \(K=\kappa(u)/(2n(x_u))\). Interpolate \(X=X_0-JT\) as a degree-two polynomial from that triple: \(X_0\) interpolates \(L_4\) divided by the displayed scaled defect and \(T\) interpolates the defect itself. The checker multiplies both by \(2u^2\kappa(u)n(x_u)n(y_u)\), a true unit. At the rear the two S scaled defects are \(n(-x_v),n(-y_v)\), and the actual D at \(h\) has scaled defect \(n(-x_v)/\kappa(v)\) from the true scale. Thus the three rear U equations are affine in \(J\), with every denominator supported by actual guards.

The [uniform trace](../sdirk-eight-all-dirty-uniform-trace/README.md) multiplied by \(K\) gives the fourth affine row, as \(D_3=DM+(b/L)t A_2\) and \(DM\) is even. Its odd scaled coefficients use only \((b/L)X(0)\) and \((b/L)[t^2]X\). No affine \(J\) coefficient is divided out. An actual \(J\) forces all six pairwise two-by-two minors to vanish, including true rank-zero cases.

The actual \(u\ne v\) gives the rear graph relation \((\Phi(v)-\Phi(u))/(v-u)=0\), a polynomial of exact nominal degree four in \(v\). After stripping only factors of the true phase and literal-geometry guards, project each affine minor against that divided difference in \(v\), then project against \(\Phi(u)\) in \(u\). Every common finite root forces each full nominal resultant zero by evaluation on the specialized Sylvester image. No specialization of a possibly vanishing leading coefficient is assumed invertible for this necessity. Remove only guard factors independent of the projected variable at each step. The common \(h\) projection has degree 68, the fourth powers of three quartics and one quintic.

For each irreducible \(h\) factor, take the **simultaneous** exact \(u\) gcd of \(\Phi\) and all retained \(v\) projections in its coefficient quotient. Each is linear. In all three quartic coefficient fields it forces the actual front S numerator \(n(x_u)\) to vanish; in the quintic field it forces \(u=0\). These are genuine guard violations, so no actual second gap or affine rank can remain. This completes the distinct-gap exclusion without treating a resultant condition as sufficient.

Run **SYMPY_GROUND_TYPES=flint python check_equal_constant.py** and **SYMPY_GROUND_TYPES=flint python check_distinct_constant.py**, with SymPy 1.14 and Python-FLINT 0.8. This is exact characteristic-zero source proof and replay, not an end-to-end Lean theorem or an increase to the general stage floor.
