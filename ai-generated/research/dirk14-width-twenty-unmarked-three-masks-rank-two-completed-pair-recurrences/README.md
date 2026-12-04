# Completed reflected repeat pairs fix the third and fourth physical-clock equations

**Scope.** In the actual cleared three-mask \(f_4=4\), nonzero moving-coupling real ordinary width-twenty order-14 \((e_6,e_7,e_{11})=(13,14,20)\) cell, let \(k=2\) and assume a singleton exterior terminal. Assume both actual repeat pairs are completed before their next distinct reflected weighted proper event. The real reflected second clock is \(y_1=2y_0\) by the pinned grade-nine chronology. Then both components of \(D_3\) on the two actual repeat differences are nonzero. This directly excludes the same localized-cubic subcase as the compensated fold. The remaining third and fourth distinct reflected weighted proper clock choices each satisfy an exact nonzero reduced polynomial of degree at most seven; live denominator roots are retained with their actual head equations. No general impossibility of the remaining branch, or any non-singleton-terminal claim, is made.

## 1. The true first-pair row difference calibrates its coefficient

Use reflected physical order, lower triangular transpose \(N\), and \(Y=I-C\). Write \(y_0,y_1,y_2,\ldots\) for the distinct nonzero reflected clocks in order of their first physically nonzero ordinary weight. At least five such labels exist by positivity of the ordinary Gram \(\int_0^1 yq(y)^2\,dy\) on \(\deg q\le4\), which the original scalar moments realize (through degree nine).

In original physical order let \(q_0>p_0\) and \(q_1>p_1\) be the genuine equal-clock/equal-head pairs, and let \(\eta_0,\eta_1\) be their later-minus-earlier differences. Use the actual row decomposition from the [compensated two-pair fold](../dirk14-width-twenty-unmarked-three-masks-rank-two-compensated-fold/README.md):
\[
                 \eta_i A=B_{i0}\eta_0+B_{i1}\eta_1+\lambda_i\beta,
                     \qquad \beta=(Ybw)^{\mathsf T}.
\]
Write \(D_3=d_0\eta_0+d_1\eta_1\), with \(d_0\ne0\) and \(d_0\lambda_0+d_1\lambda_1=0\).

The completed first pair has opposite ordinary weights. Its clock is not a live pole, by the [regular-pole weight guard](../dirk14-width-twenty-unmarked-three-masks-regular-pole-weight-coupling/README.md), so this pair is its entire exterior head group. Set \(b_{q_0}=B_0\ne0\). At either second-pair row \(i\) all the ordinary weighted \(y_0\) taps come from the first pair, giving
\[
                              t_{0,i}=B_0(\eta_0 A)_i .
\]
Since the only proper weighted input clocks are \(y_0,y_1\) there, the genuine \(D_2=0\) gives
\[
                 (D_3)_i=b_i y_1^3/6+t_{0,i}y_0(y_0-y_1).
\]
Sum on the two equal-head second-pair rows. \(D_3\) sums zero on the pair, and both core differences sum zero there. Its actual ordinary weight pool is nonzero, as paid by \(T(c_{q_0})=0\), the degree-at-most-one nonzero \(T\), and the genuine higher chronology. The true second head \(w_1\) is nonzero, and the sum of \(t_{0,i}\) is \(B_0\lambda_0 y_1w_1\) times that ordinary pool. Using \(y_1=2y_0\) gives
\[
                                \alpha w_1=2/3,\qquad \alpha\coloneqq B_0\lambda_0.
\]
In particular \(\lambda_0\ne0\), so \(d_1\ne0\). Both repeat pairs already have a genuine grade-ten extension discrepancy, by the actual line \(\mathbb R\lambda\) from the prior packet.

## 2. The third reflected proper clock is a finite real candidate

On the first row of a third distinct weighted proper clock \(y\), or on any row at that clock before the fourth distinct weighted proper event, the proper weighted labels of the prefix are contained in \(y_0,y_1,y\). The first-pair weighted tap is still \(B_0(\eta_0 A)_i\). This row is outside the two repeated classes, so its core terms vanish and \(t_{0,i}=\alpha\,y b_iw_i\). Its weight \(b_i\ne0\) and head \(w_i\ne0\): at a pole both actual classes are regular with nonzero weights and no additional repeats, while off poles the only root of the nonzero degree-one \(T\) has already been used by the first proper clock. The original \(D_3,D_4\) vanish at this row because they are local on the first two repeated classes.

Apply the true moment equations to the polynomial \(X(X-y_1)(X-y)\), which kills the other weighted proper inputs and the diagonal. Thus
\[
 t_{0,i}y_0(y_0-y_1)(y_0-y)
      = b_i J[X(X-y_1)(X-y)](y)
      = b_i y^3(2y_1-y)/12 .
\]
With \(y_1=2y_0\) and \(\alpha=2/(3w_1)\) this is
\[
                        w_i=\frac{w_1 y^2(4y_0-y)}{8y_0^2(y-y_0)} .
\]
In particular \(y_2\ne4y_0\). At an actual pole this formula is still on the finite physical head, not a divided scalar profile. If the third proper clock is a pole, its two different weighted head values cannot both precede the fourth proper event; the preceding formula would make them equal. Thus that fibre must also straddle a further proper event.

Clearing the actual scalar clock relation gives the exact polynomial
\[
          8y_0^2(y-y_0)L_7(1-y)-w_1 y^2(4y_0-y)S(1-y)=0 .
\]
It has degree exactly eight because the second summand has degree at most six and \(y_0\ne0\). It vanishes at the already used \(y_1=2y_0\) by the exact original relation at that clock, and so after dividing by \(y-y_1\) gives a nonzero degree-seven candidate equation for \(y_2\). An actual live pole may be a root of the cleared equation even if its actual head is not the required one; the uncleared head equation above remains an obligation.

## 3. The fourth reflected proper clock has a second nonzero reduced equation

The actual \(D_5\) lies in \(M_5\) and has zero terminal coordinate. By the true moving plane and singleton exterior terminal, on rows outside the two repeat classes it equals \(\gamma\,Ybw\) for one scalar \(\gamma\). At the third proper pivot \(y_2\) the degree-four polynomial \(X(X-y_0)(X-y_1)(X-y_2)\) kills every weighted proper input. Since only \(D_5\) can correct the scalar read, the actual value \(w_2\) calibrates
\[
                  \gamma=-\frac{J[X(X-y_0)(X-y_1)(X-y_2)](y_2)}
                                      {y_2w_2}.
\]
Here the denominator is proven nonzero.

At a fourth proper row \(y\), let \(P_y(X)=X(X-y_1)(X-y_2)(X-y)\). It kills all weighted contributions other than those from the original first pair; at this row the same moving tap formula is \(t_{0,i}=\alpha\,yb_iw_i\). The literal \(D_5\) correction gives
\[
       y w_i\,[\alpha y_0(y_0-y_1)(y_0-y_2)(y_0-y)-\gamma]=J P_y(y).
\]
If the bracket vanishes at an actual nonzero \(y\), the exact integral must be zero, which requires \(3y^2-5(y_1+y_2)y+10y_1y_2=0\). A nonzero bracket fixes the head even at a live pole, so two distinct pole heads cannot both occur by the next proper event in that nonzero-bracket case.

Combine with \(w_i S(1-y)=L_7(1-y)\) to obtain the necessary polynomial
\[
       y[\alpha y_0(y_0-y_1)(y_0-y_2)(y_0-y)-\gamma]L_7(1-y)
                               - J P_y(y)\, S(1-y)=0 .
\]
Its first term has degree nine with nonzero leading coefficient, and the other has degree at most eight. It has both \(y=0\) and \(y=y_2\) as roots: at the already used third pivot the same degree-four probe with a repeated \((X-y_2)\) factor is a genuine earlier-order read, while at zero both terms vanish. Thus the remaining distinct fourth clock has at most seven real candidates after division by these two already known factors. As in the third equation, no true live pole is discarded by the clearing, and the actual unmultiplied head equation remains available there.

## Replay

Both exact modes check the reflected moment cancellations, normalization coefficient \(2/3\), exact integrals, and degree counts. The true values, terminal moving line and chronology are pinned prerequisites. No actual stage is removed in this refinement; the independent folded subcase is the one in the pinned fold packet.
