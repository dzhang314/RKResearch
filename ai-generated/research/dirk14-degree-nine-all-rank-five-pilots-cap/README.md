# The rank conditions force a Cauchy contrast for an arbitrary ninth row

One need not prescribe the ninth row as a Cauchy pilot. In the real, disjoint, degree-nine \(14+6\) chart described below, **no choice of a ninth physical row** following the normalized eight-row endpoint core permits four subsequent pairwise distinct, non-anchor measured abscissae in consecutive rows. This includes the [nonzero-cubic ninth pilot](../dirk14-degree-nine-complete-nonaliased-ninth-pilots/README.md), zero or repeated abscissae, and a prospective singular degree-four decoder. The older transfer did not cover these cases as stated. Three subsequent abscissae have actually been attained. This is a restriction on one core, measurement chronology and decoder, **not** an exclusion of all twenty-stage DIRK methods.

## Hypotheses, and which rank is earned

* Assume an eight-row endpoint core as in [seed transfer](../dirk14-degree-nine-endpoint-seed-transfer/README.md): a seven-row order-seven seed with both stated adjoints, followed by its output as a clean eighth row. Normalize that nonzero abscissa to \(1\), and write \(C\) for the diagonal of the normalized stage abscissae. The first abscissa is \(0\); the first and eighth rows are exact through size eight. Let \(E_0,E_1\) be their coordinate functionals, and let \(\boldsymbol\beta^\top\) be the padded seed output. On the core assume \(\dim F_6=4\), with annihilator spanned by \(E_0,E_1,\boldsymbol\beta^\top,\boldsymbol\beta^\top C\). Here \(F_k\) denotes the span of true stage defects through size \(k\). Assume \(F_7=F_6+\langle\mathbf d\rangle\) where \(\mathbf d=C^3(A\mathbf x^{\odot2}-\mathbf x^{\odot3}/3)\) and \(D=\boldsymbol\beta^\top C\mathbf d\ne0\). The two coordinates and \(\boldsymbol\beta^\top\) vanish on \(\mathbf d\). These conditions hold in the published examples; they are not conclusions for an arbitrary eight-row DIRK core.
* Assume the final old block has the degree-nine scalar decoder: it reproduces scalar polynomials through degree nine and its kernel is precisely the genuine \(F_6\). In particular \(F_6\) has rank four there and the scalar columns and \(F_6\) are complementary. Keep the disjoint order-fourteen hypotheses which impose the [eighth- and ninth-order Jacobi profile spaces](../dirk14-degree-nine-jacobi-ninth-rigidity/README.md) on the seven measured old stages. These include the two clean anchors. After the unmeasured ninth row, all subsequent stages in the argument are measured, individually exact through size seven, pairwise distinct, and different from the anchors. The decoder and Jacobi conditions are assumptions here.
* The final decoder implies that \(F_6\) still has rank four at row nine. Its rank through size seven there is **then forced to be five**, not six: the [two-row Hermite argument](../dirk14-degree-nine-rank-six-ninth-hermite-obstruction/README.md) uses only the preceding core ranks, the four-dimensional cubic scalar decoder on the eight old rows, the stated endpoint evaluations and integrals, and two new distinct measured sites. The cubic decoder follows here because restriction of \(E_0,E_1,\boldsymbol\beta^\top,\boldsymbol\beta^\top C\) to cubics gives endpoint values and the first two exact integrals, an invertible system. Thus no ninth row or pilot moment law is prescribed. **Nonsingularity of the ninth quartic decoder is earned below**, not made an extra assumption.

## Extract the extra functional from the clocks

Let \(r\) and \(\sigma\) denote the actual ninth abscissa and diagonal. Pad the original four rows of the annihilator by zero. Its dimension on the nine coordinates is five. Choose a fifth row \(F\), necessarily with nonzero ninth coefficient. Subtract multiples of \(\boldsymbol\beta^\top C\) and then \(\boldsymbol\beta^\top\) to ensure
\[
                               F(\mathbf d)=F(C\mathbf d)=0.                              \tag{1}
\]
The first adjustment uses \(D\ne0\); the second preserves the first equality and again uses \(D\). Therefore \(F\) annihilates \(F_7\). Multiplying an original defect by the clock or extending it by \(A\) raises its size by at most one (the scalar primitive discrepancy is itself an original defect). Consequently \(FC\) and \(FA\) annihilate \(F_6\). Their ninth coefficients are exactly \(rF_9,\sigma F_9\). Subtract the corresponding multiple of \(F\) and restrict to the first eight coordinates. Equation (1), applied to the clock difference on \(\mathbf d\), removes its \(\boldsymbol\beta^\top C\) coefficient. We obtain, on **all** columns,
\[
 FC-rF=aE_0+bE_1+c\boldsymbol\beta^\top,\qquad
 FA-\sigma F\in\langle E_0,E_1,\boldsymbol\beta^\top,\boldsymbol\beta^\top C\rangle.       \tag{2}
\]
Adding multiples of \(E_0,E_1\) to \(F\) preserves (1). Use this freedom to remove the terms \(aE_0,bE_1\) in the clock formula whenever the corresponding abscissa differs from \(r\).

For the scalar quartic \(Q(X)=X(X-1)(5X^2-5X+1)\) and quintic \(Q_1(X)=X(X-1)(14X^3-21X^2+9X-1)\), both anchors and both integrals vanish. Put \(\mathcal I p(X)=\int_0^X p(t)\,dt\). Since \(F\) kills the genuine scalar primitive errors through size seven, (2) implies
\[
                  F(\mathcal I Q)=\sigma F(Q),\qquad F(\mathcal I Q_1)=\sigma F(Q_1).       \tag{3}
\]

## The zero seed coefficient cannot occur

If \(c=0\) in (2), the terms at matching endpoints that the preceding adjustment could not remove already vanish: the corresponding coordinate of \(F(C-rI)\) is zero. Thus \(FC=rF\). On scalar polynomials \(F\) is \(\alpha\) times ordinary evaluation at \(r\), where \(\alpha=F(\mathbf1)\). If \(\alpha=0\), the nonzero row \(F\), padded through row fourteen, annihilates the final scalar columns and \(F_6\), contrary to the assumed final decoder. For \(r=0,1\) subtract \(\alpha E_r\) and the same contradiction results; its ninth coefficient is still nonzero.

At a proper real \(r\), equation (3) would make the two primitives proportional to their endpoint integrands with the same multiplier. Set \(B(X)=X^2(X-1)^2\). Direct calculation gives
\[
 \frac{(\mathcal I Q)Q_1-(\mathcal I Q_1)Q}{B^2}
                       =\frac{7(2X-1)^2+1}{12}>0                                         \tag{4}
\]
over the reals. This precludes the proportionality at every proper real site. No division by \(Q(r)\) was needed.

## A proper ninth abscissa automatically obeys the previous transfer

Scale \(F\) so that \(c=-1\). At \(r\notin\{0,1\}\) both endpoint terms were removable, so \(F(C-rI)=-\boldsymbol\beta^\top\). Apply it to the polynomial quotient \([p(X)-p(r)]/(X-r)\). On degree at most seven, scalar seed moments through six are exact; hence
\[
 F(p)=\alpha p(r)-\int_0^1\frac{p(X)-p(r)}{X-r}\,dX.                                    \tag{5}
\]
This holds even if a non-anchor seed node equals \(r\); the argument uses polynomial division, not coordinatewise inversion. Write \(H_r(p)\) for the integral in (5). If \(F(Q)=0\), equation (3) would force \(F(\mathcal I Q)=0\) too. But
\[
 (\mathcal I Q)(r)H_r(Q)-Q(r)H_r(\mathcal I Q)=r(r-1)/120\ne0.                            \tag{6}
\]
Thus \(F(Q)\ne0\); the five quotient functionals separate all quartics because \(Q\) spans the kernel of the four older ones there. This proves the needed nine-row decoder.

Equations (1), (2), (5) are precisely the properties of the old functional used to form the seven columns in the transfer. In particular the proof of the table uses \(F(\mathbf d)=F(C\mathbf d)=0\), not a vanishing ninth cubic defect on its own. All seven entries of the table and the consequent necessary four ninth profiles carry over. Thus the [combined regular/singular cap](../dirk14-degree-nine-singular-third-site-exclusion/README.md) applies for every proper real \(r\). In the independent physical replay, the newly covered pilot really has a nonzero cubic defect; both identities (2) are checked coordinate by coordinate on its nine real rows.

## Repeated anchor: the missing term is a derivative, not another free moment

At \(r=0\) or \(1\) the remaining part of the clock law is \(F(C-rI)=-\boldsymbol\beta^\top+\mu E_r\). Evaluating the same polynomial quotient at its removable singularity gives \(p'(r)\), with a **plus** sign. Adjust \(F\) once more by \(E_r\) so that \(F(\mathbf1)=0\). Then
\[
                         F(p)=\mu p'(r)-H_r(p).                                           \tag{7}
\]
This includes a possible seed atom at the same value; the original polynomial integration proof needs no absence of such atoms. Substituting (7) in (3) gives
\[
 F(Q)F(\mathcal I Q_1)-F(Q_1)F(\mathcal I Q)=-(30\mu-1)/5400
\]
at either anchor. Thus \(\mu=1/30\) and \(F(Q)\ne0\) there as well. The same seven-column transfer now holds with (7) replacing (5), because its table uses just (1), (2), the values of \(F\) on the scalar powers and known seed adjoints.

Here is how to check that the changed scalar functional cannot rescue the singular case. Define \(P=Q_1-[F(Q_1)/F(Q)]Q\), and take \(U\) to be the quartic of the transfer killing the endpoint evaluations, integral, and \(F\), with first moment \(1\). Put \(g_3=F(\mathcal I U)\). The following polynomials and constants are exact:
| \(r\) | \(\sigma\) | \(g_3\) | \(3\mathcal I P/B\) | \(\mathcal I U/B\) |
|---:|---:|---:|---|---|
| \(0\) | \(1/6\) | \(7/6\) | \(7X^2-6X+1\) | \(-10(16X-5)\) |
| \(1\) | \(-1/6\) | \(-7/6\) | \(7X^2-8X+2\) | \(10(16X-11)\) |

If the physical scale is not a Jacobi root, the two eighth amplitudes vanish on account of the clean old row. As in the third-site proof the required exact integrands then include \(P,XP+\mathcal I P,U\). Its polynomial derivation still holds: the extra \(\mu E_r\) in the clock law vanishes on \(P,\mathcal I P\). The first measured proper site \(u\) would therefore have zero diagonal with \(\mathcal I P(u)=\mathcal I U(u)=0\), whereas the last two entries of either row of the table are coprime. This earns the Jacobi-root restriction.

At a Jacobi scale the same two integrands \(P,XP+\mathcal I P\) are exact if both singular amplitude equalities hold. The first proper site would then solve \(\mathcal I P(u)=0\) and \(F(j)(\mathcal I U)(u)=g_3j(u)\), with \(j(X)=XJ_6(1-sX)\). Eliminate \(u\) from the displayed quadratic for \(\mathcal I P/B\) and this last polynomial. The replay checks over the rationals that the resultant is relatively prime to the sextic scale polynomial, at each anchor. Thus the double equality cannot occur even at a first proper site. Otherwise the original ninth equations force the full polynomial-residual geometry, which admits no fourth site.

The result is exact algebra and an outward replay, not a Lean formalization. It leaves other eight-row cores, interposed donor stages, repeated measured abscissae, and overlaps not satisfying the same decoder and Jacobi hypotheses open.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
