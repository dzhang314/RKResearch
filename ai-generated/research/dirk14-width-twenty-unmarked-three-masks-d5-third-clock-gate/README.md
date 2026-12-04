# The exact fifth reflected defect excludes early completed proper fibres

**Scope.** Work with an actual real ordinary 20-stage order-14 lower-triangular tableau in the cleared non-\(C(2)\) three-mask \(f_4=4\) branch, ranks \((e_6,e_7,e_{11})=(13,14,20)\), nonzero ordinary moving coupling, and singleton exterior terminal. Stop just before the first weighted row at the third distinct proper reflected clock. The following hold.

* At invariant rank two, **neither** of the first two actual reflected literal repeat pairs can complete before the stop with nonzero ordinary pair pool, and no alternate-head singleton of either leading proper live pole can occur before the stop. This includes arbitrarily supported (not necessarily localized) \(D_3\). A completed canceling pair survives this test, must be off-pole at the unique possible root of \(T\), and can occur at at most one of those two labels.
* At invariant rank three, with exactly one irregular pole and its four distinct heads furnishing one of the two charged local directions, **exactly one original physical row of each of the first two proper clocks** is before the stop, whichever clock is the irregular one. This includes both numerical-doubling orientations, multiple poles, and zero weights among the four irregular rows.
* In either branch, the third weighted proper clock has a nonzero actual head and satisfies the nonzero quadratic in (8), whose two coefficients come from the original moving components. In particular, when \(D_3\) is localized to the first charged clock the third proper clock is exactly twice the second. If the second is a live pole, that third clock cannot be a live pole.

The first conclusion also applies to rank three with one irregular pole if both charged local directions are literal repeats. In that extension an alternate singleton is excluded if its weight is nonzero; a canceling ordinary pair is possible only at the irregular pole. The third-clock conclusions apply there too.

This is an actual order-condition argument. No tableau is projected or folded. Physical rather than numerical order determines the stop. These exclusions do not cover all width-20 tableaux.

## 1. A shared third-pivot contradiction

Set \(Y=I-C\), \(\beta_i=y_i b_i w_i\), and read the original reflected lower-triangular transpose, including its true diagonal. Let \(K\) be the two-dimensional square-local annihilator: it is the span of the two literal differences when both charged directions are repeats; in the four-distinct-head branch it is the span of the four-head \(\nu\) and the other literal difference. The true \(D_2=0\), \(D_3,D_4\in K\), and \(K A\subset K+\mathbb R\beta\) in original row notation are established in the pinned rank-two and rank-three inputs. In each stated branch
\[
                            D_5=D_5^{K}+\gamma\beta,\qquad D_5^{K}\in K .
\]
Indeed the true \(D_5\in M_5\) has zero terminal coordinate, so its moving part along the actual plane \(bw,C(bw)\) is a multiple of \(\beta\). The remaining local part lies in \(K\) because \(D_5,\beta\in M_5\) both kill the genuine \(w^{\odot2}\in E_8\); there is at most one irregular group. The actual terminal is singleton, its \(b_s w_s\ne0\), and all local core vectors vanish there, so this zero-terminal restriction is literal.

Write \(x,z\) for the first two numerical proper clocks in either orientation. A row at \(x\) before the stop sees only these two weighted nonzero input clocks. Write \(t_z\) for the total earlier ordinary weighted tap from \(z\). Eliminating the own-clock tap in the exact second moment, then using the relation \(X^2=(x+z)X-xz\) on \(x,z\), gives the original identities
\begin{align}
 D_{3,i}&=b_i x^3/6+t_z z(z-x),\\
 D_{4,i}&=(x+z)D_{3,i}+b_i x^3(x-2z)/12,\\
 D_{5,i}&=(x+z)D_{4,i}-xzD_{3,i}+b_i x^4(3x-5z)/60. \tag{1}
\end{align}
In the moment recurrence the zero input clock contributes zero since all tested monomials have positive degree. These equations also apply when \(b_i=0\).

Here is the shared contradiction. Suppose \(x=2z\), and the actual weighted \(z\) tap at the third distinct proper pivot \(i\) of clock \(y\) has the form \(a y b_iw_i\). Suppose the earlier rows have forced
\begin{equation}
                             \gamma=(3/2)a x^4/120. \tag{2}
\end{equation}
At this third row, \(b_i y\ne0\), and the true \(D_3,D_4\) vanish, while \(D_{5,i}=\gamma y b_iw_i\). Put \(P(X)=X(X-x)(X-y)\), which kills every possible weighted input except those at \(z\). Its degree-three read gives
\begin{equation}
                       12a z(z-x)(z-y)w_i=y^2(2x-y). \tag{3}
\end{equation}
Subtract \(z\) times its read from the degree-four read of \(XP\). The input taps cancel exactly. Using \(J(XP)(y)=y^4(5x-3y)/60\) and the true \(D_5\) correction gives
\begin{equation}
                         120\gamma w_i=y^2(6y^2-15xy+10x^2). \tag{4}
\end{equation}
Combine (2)–(4), using \(z=x/2\) and \(xy\ne0\), without dividing by either head or moving coefficient. This yields
\[
 (2y-x)(6y^2-15xy+10x^2)-x^2(2x-y)=12(y-x)^3=0.
\]
It contradicts the actual \(y\ne x\).

An elementary way to earn (2) is a same-head class at \(x\) completed before the stop, with nonzero ordinary weight pool, whose \(D_3,D_4\) and local \(D_5^K\) sums vanish. A singleton off both local directions also qualifies if its ordinary weight is nonzero. Summing the second equation of (1) gives \(x=2z\). If the actual opposite tap has the form
\begin{equation}
                          t_z=L_i+a x b_i w_i, \tag{5}
\end{equation}
with zero sum of \(L_i\) on the class, then the first identity summed on the class gives \(a w_x=2/3\). The last one gives \(\gamma w_x=x^4/120\); here \(3x-5z=x/2\). Hence (2). This deduction uses the constant actual head of the class and its nonzero weight pool, not individual nonzero weights or signs.

## 2. Two literal local directions: every noncanceling early completion is excluded

By the [rank-two chronology](../dirk14-width-twenty-unmarked-three-masks-rank-two-repeat-grade-nine/README.md) or the [rank-three two-literal case](../dirk14-width-twenty-unmarked-three-masks-rank-three-irregular-clock/README.md), the two directions in \(K\) are literal pair covectors \(\eta_z=e_q^{\mathsf T}-e_p^{\mathsf T}\) at the first two distinct weighted proper clocks, with \(q>p\) in original physical order. All other head classes are singletons. Let there be a filled repeat of nonzero ordinary pair pool, or a weighted alternate-head singleton, at one clock \(x\) before the stop. It qualifies for the sum of (1) above and forces \(x=2z\).

At the opposite clock \(z\), a weighted alternate-head singleton before the stop would force \(z=2x\) by (1), which is impossible. At rank two any such singleton is at a regular pole and has nonzero ordinary weight; when the opposite clock is the unique rank-three irregular pole, a zero-weight singleton is harmless. If the opposite pair has nonzero ordinary pool, its partner \(p\) cannot occur before the stop either, by the same summed \(D_4\) equation. Therefore only its \(q\) row has a weighted tap to each earlier \(x\) row and the true third pivot, and \(A_{p i}=0\) at these coordinates. If the opposite pair instead has zero pool, \(b_p=-b_q\); its total weighted tap, wherever \(p\) occurs, is exactly \(b_q(\eta_z A)_i\) by original triangularity. At rank two cancellation can only occur off the poles, because every regular pole head class has nonzero ordinary pool, and the zero pool gives a root of \(T\), of degree at most one. At rank three \(T\) is constant and nonzero, making all off-pole and regular-pole class pools nonzero. Hence cancellation is possible only at the irregular pole, and in either case at most one of the two pair pools is zero.

In either case, the true \(\eta_z A\) decomposition in \(K+\mathbb R\beta\) gives (5) with \(a=b_q\lambda_z\), where \(\lambda_z\) is its actual moving coefficient. Its local term sums to zero on a completed pair at \(x\) and is zero at an alternate singleton there. At the true third pivot there is no local term at all, so its weight tap is \(a y b_i w_i\). This verifies all hypotheses of (2)–(4) and gives the announced contradiction without assuming which component of \(D_3\) vanishes.

## 3. Rank three: exactly one raw row of each of the first two proper clocks

Use the [four-head chronology](../dirk14-width-twenty-unmarked-three-masks-rank-three-four-head-third-clock/README.md). Let \(x\) be the irregular clock and \(z\) the literal repeat clock in this section. The local irregular direction \(\nu\) has four nonzero coordinates and annihilates \(1,w,w^2\). The rank-three \(T\) is constant and nonzero, so the ordinary pool of the opposite literal pair is nonzero, whether it is off-pole or at a regular pole. We first show that at least two early irregular raw rows are impossible.

**When \(x\ne2z\).** By (1), \(b_i=\xi\nu_i\) with common \(\xi\ne0\) on all early irregular rows. The last equation of (1), with \(D_3,D_4\) local and \(D_5=D_5^K+\gamma\beta\), now force \(\gamma=0\) if at least two heads there are distinct: all terms except \(\gamma x b_i w_i\) are already proportional to \(\nu_i\), and each \(b_i\ne0\). Then the opposite literal pair cannot complete before the stop even if \(z=2x\). If it were completed, summing \(D_4\) would force \(z=2x\), but the sum of \(D_5\) would then be the nonzero pool times \(z^5/120\), impossible because \(D_5\in K\). The same argument on a weighted alternate-head singleton forbids it before the stop. As a result (5) genuinely holds on the early irregular rows with only the opposite \(q\) contributing, and it holds with zero local term at the actual third pivot.

If the irregular fibre is first, \(D_4=(3x/2)D_3\) on it from the initial proper pivot. Compare (1), divide \(x-2z\ne0\), and obtain \(D_{3,i}=b_i x^3/6\) on the early irregular rows. Thus \(t_z=0\). The coefficient \(a=b_q\lambda_z\ne0\) because the second charged direction has nonzero moving coefficient. Equation (5) and \(b_i=\xi\nu_i\) would give identical heads on the early rows, impossible.

If the irregular fibre is second, use \(b_i=\xi\nu_i\) and (5) in the \(D_3\) equation of (1). Since \(z(z-x)\ne0\), two distinct early heads force \(a=0\). The opposite tap to the true third pivot is therefore zero. On that actual pivot all \(D_2,D_3,D_4,D_5=0\), including \(D_5\) because \(\gamma=0\). The degree-four polynomial \(X(X-y)(X-x)^2\) annihilates all its contributing weighted proper samples, so its exact primitive at \(y\) would have to vanish. Substituting \(X=yt\) makes this primitive \(y^3\int_0^1 t(t-1)(yt-x)^2\,dt\), strictly nonzero for every \(y\ne0\). Contradiction.

**When \(x=2z\).** The literal opposite cannot complete or have an alternate singleton early, by its own \(D_4\) identity. Thus (5) holds with local \(L_i\) proportional to \(\nu_i\) and with the literal \(a=b_q\lambda_z\); its third-pivot tap has no local term. The first equation of (1) gives
\[
                 b_i(1-(3/2)a w_i)=\xi\nu_i
\]
on all early irregular rows. The last equation, with \(3x-5z=x/2\), gives
\[
                 b_i(1-(120\gamma/x^4) w_i)=\xi'\nu_i .
\]
If the two coefficients of \(w_i\) differ, subtracting and then substituting gives both \(b_iw_i\) and \(b_i\) proportional to \(\nu_i\) on those rows. The first actual weighted pivot there makes the latter constant nonzero, so any two heads would coincide. Two early rows therefore force (2), and (3)–(4) rule out the distinct third clock. This proves there is exactly one early irregular raw row, in all orientations.

Finally suppose the opposite literal clock \(z\) does have a completed class or an alternate-head singleton before the stop. Its class pool is nonzero and its \(D_4\) sum forces \(z=2x\). With only one early irregular raw row \(q_{\rm irr}\), every other row on \(\nu\) is strictly earlier physically than the third pivot and all earlier-in-reflection literal rows. Thus for such a row \(i\) the opposite weighted tap is
\[
       b_{q_{\rm irr}} A_{q_{\rm irr},i}
       =\frac{b_{q_{\rm irr}}}{\nu_{q_{\rm irr}}}(\nu A)_i .
\]
The local term of this expression sums zero on the literal pair, and is zero at an alternate singleton and the third pivot. This is exactly (5) for the doubled clock \(z\), with roles \(x,z\) reversed and \(a=(b_{q_{\rm irr}}/\nu_{q_{\rm irr}})\lambda_{\rm irr}\). The shared contradiction applies again. Thus the opposite literal clock also has exactly one early original raw row.

## 4. The surviving third clock has an exact common quadratic

In all the stated cases, at the third weighted proper pivot the true preceding taps from the first two proper clocks \(u,v\) have the form
\[
                       t_u=a_0 yb_iw_i,\qquad t_v=a_1 yb_iw_i .
\]
For an ordinary pair this is because the partner is later in reflected order or the two weights cancel; for the irregular direction it follows from its single early representative as above. The factor \(a_1\ne0\): the second local direction has nonzero moving coefficient since the kernel is \(D_3\) and its first component is nonzero, and the actual pivot weight and local coefficient used in the factor are nonzero. The actual third head \(w_i\) cannot vanish: both older taps would vanish, and the exact second moment would give only its own-clock diagonal \(y/2\), making \(D_{3,i}=b_i y^3/6\ne0\) off the local core.

Use the original degree-three probes \(X(X-v)(X-y)\) and \(X(X-u)(X-y)\); these isolate the first and second weighted proper taps, respectively. They give the two head equations
\begin{align}
 12a_0 u(u-v)(u-y)w_i&=y^2(2v-y),\\
 12a_1 v(v-u)(v-y)w_i&=y^2(2u-y).
\end{align}
Consequently the actual third proper clock satisfies
\begin{equation}
              a_0 u(u-y)(2u-y)+a_1 v(v-y)(2v-y)=0. \tag{8}
\end{equation}
This polynomial is nonzero: the two monic quadratics have distinct linear coefficients and \(a_1v\ne0\). If \(D_3\) is localized first, its first moving coefficient is zero, so \(a_0=0\) and \(y=2v\) since \(y\ne v\). The fixed coprimality of \(L_7(X),L_7(2X)\) and the shifted Legendre reflection then exclude both \(v\) and \(y\) being live poles.

## Replay

The index verifies the actual rooted rank and physical hypotheses. The two exact replay modes check the \(D_5\) recurrence, the calibrated cubic factor, the strictly signed primitive, and the nonzero quadratic. These checks are separate from the mathematical provenance and make no global width or Lean-native claim.
