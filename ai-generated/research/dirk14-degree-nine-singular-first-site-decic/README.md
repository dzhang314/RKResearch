# A singular continuation has zero first diagonal and only 28 real scale/site candidates

Use the nine-row degree-four decoder, the endpoint seed with off-seed pole \(r\), its actual rank-preserving Cauchy row and the assumptions of [the seed-transfer theorem](../dirk14-degree-nine-endpoint-seed-transfer/README.md). Consider four following distinct proper measured sites, exact through size seven and attaining all eighth- and ninth-order Jacobi traces, with the old scale \(s\) at a Jacobi zero. The [regular theorem](../dirk14-degree-nine-regular-geometry-complete-cap/README.md) forbids the full degree-seven polynomial-residual condition, but does not alone exclude a singular two-amplitude chart. Here is what a singular escape would have to do. Its first new diagonal must be zero. Its normalized first new abscissa determines the pole explicitly and must satisfy a single degree-ten equation. On the six scales, in increasing order, this gives respectively **4, 6, 4, 4, 4, 6 real candidates**. No positive complete method is claimed.

## Why merely making the two-amplitude determinant zero is not sufficient

Use \(F\) for the original normalized Cauchy linear functional (on scalar powers through seven it uses only moments through six) and \(R\) for the residual of the new suffix rows. The five polynomials \(p_u,p_v,W_5,W_6,W_7\) in the canonical table of [seed transfer](../dirk14-degree-nine-endpoint-seed-transfer/README.md) have zero \(F\)-value. They are independent: the first two are separated by their integral and first moment; the last three have successive degrees five, six, seven. Each has residual in the target space \(V\). They span the kernel of \(F\) in \(X(X-1)\mathbb R[X]_{\le5}\), because the quartic
\[
 Q(X)\coloneqq X(X-1)(5X^2-5X+1)                                                        \tag{1}
\]
has nonzero \(F(Q)\), by decoder nonsingularity. The normalized Jacobi polynomial \(j(X)=X J_6(1-sX)\) belongs to this six-dimensional space and its primitive belongs to \(V\) by the exact Jacobi identity. Consequently, modulo vectors in \(V\),
\[
 Tj\equiv -R(j)\equiv -F(j)R(Q)/F(Q).                                                    \tag{2}
\]
The constant factor \(s\) previously multiplying \(j\) is absorbed into its amplitudes here. The last two named ninth profiles in the seed-transfer theorem thus reduce to \([K-\kappa F(j)]R(Q)/F(Q)\) and \([g_3-\eta F(j)]R(Q)/F(Q)\). If either scalar is nonzero, the full polynomial trace follows and contradicts the regular four-site theorem. Both stronger equalities are necessary:
\[
                         K=\kappa F(j),\qquad g_3=\eta F(j).                               \tag{3}
\]
In fact any other original eighth defect \(f\) can also be normalized by subtracting its seed zeroth and first moment columns. Its old polynomial then has only the \(F\) coordinate remaining, and its measured part is a multiple \(\xi_f j\). The same calculation on its genuine ninth extension gives \(F(f)=\xi_f F(j)\) under this normalization. Thus an independent eighth defect may rule out a singular named pair; this argument never presumes the named two cover a rank-deficient actual space.

Write \(Jp(X)=\int_0^X p\). The nonzero coefficient \(g_3\) is not an extra genericity assumption. If it vanished, the rows \(F\) and \(FJ\) would be proportional on the three polynomials \(Q\), \(Q_1=X(X-1)(14X^3-21X^2+9X-1)\), and \(X(X-1)(X-1/2)\). Indeed all three kill both endpoint evaluations and the integral. The two independent determinants with \(Q\) as shared column have resultant in the contrast parameter \(\alpha\) equal to a nonzero rational constant times \(r^6(r-1)^6\). Direct rational polynomial calculation is in the replay. The actual pole is distinct from both original endpoint knots, so \(g_3\ne0\), and (3) also forces \(F(j)\ne0\).

## Why the new diagonal vanishes

Let \(P=W_5\) be the monic degree-five discrepancy; it kills both endpoints, its integral, first moment and \(F\)-value. Also \(F(JP)=0\) from the pilot law on degree five. For \(P\), the discrete residual is zero. For \(p_u,W_6\), the respective residuals are \(\eta j,-\kappa j\). Thus (3) gives an additional exact integration condition on \(Kp_u+g_3W_6\).

The polynomial \(XP+JP\) has zero endpoints, integral and \(F\)-value, as follows from \(F(Xp)=rF(p)-\int_0^1p\). It therefore lies in the span of \(p_u,P,W_6\), a basis for those four conditions on polynomials through degree six. Its coefficient on \(W_6\) is nonzero by degree. Since \(J(XP+JP)=XJP\) also has zero \(F\)-value (use \(\int JP=0\)), while \(F(Jp_u)=g_3\), \(F(JP)=0\), and \(F(J W_6)=-K\), the preceding exact integration conditions imply
\[
                  TP=JP,\qquad T(XP+JP)=XJP.                                             \tag{4}
\]
At the first new row, with normalized abscissa \(u\) and diagonal \(d\), the equations give \(dP(u)=JP(u)\) and \(dJP(u)=0\). Hence \(JP(u)=0\). Its only roots besides the old sites are simple: up to nonzero scaling \(P=Q_1-kQ\), where \(k=F(Q_1)/F(Q)\), and
\[
             J(Q_1-kQ)=\frac{X^2(X-1)^2}{6}\bigl(14X^2-14X+3-3k(2X-1)\bigr).             \tag{5}
\]
The two real quadratic roots differ (in \(X-1/2\) their product is \(-1/28\)). Thus at a proper site \(P(u)\ne0\), forcing \(d=0\).

## An explicit finite first-site condition

From (5), \(u\ne1/2\) and \(k=(14u^2-14u+3)/(3(2u-1))\). For the polynomial \(P=Q_1-kQ\), both \(F(P)=0\) and \(F(JP)=0\) say that \(\alpha\) times evaluation at \(r\) equals the divided-difference integral there. Eliminating \(\alpha\) gives
\[
 r=\frac{u(7u-4)(7u^2-6u+1)}{2(2u-1)(14u^2-14u+3)}.                                    \tag{6}
\]
The numerator and denominator are coprime, so a zero denominator cannot be exceptional. At (6), \(P(r)\ne0\) on any realizable branch: the numerators of \(P(r)\) and its divided-difference integral are coprime, as checked exactly. Thus \(\alpha\) is fixed too. Substituting in the old degree-four moments gives
\[
   g_3=-\frac{7(2u-1)(14u^2-14u+3)}{3(7u^2-7u+2)^2},\qquad
   (Jp_u)(u)=\frac{245 u^4(u-1)^4}{14u^2-14u+3}.                                      \tag{7}
\]
Since the diagonal is zero, the first \(p_u\) residual equals \((Jp_u)(u)=\eta j(u)\). Formula (7) shows \(j(u)\ne0\), without any assumption about the first new abscissa relative to the Jacobi roots. Its remaining equation is exactly
\[
                    F(j)(Jp_u)(u)-g_3 j(u)=0.                                             \tag{8}
\]
The replay constructs (8) directly with two polynomials \(Q,Q_1\) and the divided-difference integral; no long decimal polynomial is used. Reducing by the exact sextic for \(s\), its numerator factors as a nonzero constant times
\[
                  u(u-1)(7u-3)(7u^2-8u+2)D_s(u),\qquad \deg D_s=10.                      \tag{9}
\]
The first two factors are the old sites and the next two make \(r=1\) in (6). The remaining ten-degree factor is defined explicitly in `derive.py`. The six actual algebraic scales are separately enclosed, and the signs of each specialized Sturm sequence at both infinities certify the real counts above. One disjoint rational sign-changing bracket is checked per counted root. The first scale has a candidate below \(-65{,}813\); bounded-clock searches would omit it. These are necessary candidates, not 28 actual tableaus.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
