# An early second-pole singleton forces a fold, and two interposed pairs give a quadratic third clock

**Exact scope.** Use the actual real ordinary width-twenty order-14 cleared three-mask \(f_4=4\) cell, \((e_6,e_7,e_{11})=(13,14,20)\), nonzero ordinary moving coupling, \(k=2\), and singleton exterior terminal. There are the two actual repeat pairs at the first two distinct reflected weighted proper clocks. The following additional cases are excluded.

1. If the second clock is an actual live pole and its other-head singleton occurs before the third distinct reflected weighted proper event, then a cubic defect \(D_3\) localized to the first pair is impossible by an actual compensated 18-stage fold. The second repeat need not be completed. For arbitrary \(D_3\), the second repeat partner and the other-head singleton **cannot both** occur before that third event.
2. In the genuinely interposed case where both earlier partners are after the third event in reflected order and the only earlier nonzero weighted proper rows are the two first representatives, that third reflected clock satisfies a nonzero quadratic and a literal head equation. If \(D_3\) is localized first, it is exactly twice the second clock. Consequently, in the localized-first case with first clock off-pole and both partners interposed after third, the second and third clocks cannot both be live poles. These are actual clock and causal-suffix restrictions; no overall width improvement is asserted.

Put \(y_0,y_1,y_2\) for the first three distinct reflected proper clocks with nonzero ordinary weight. Let \(p_j<q_j\) be the earlier and later physical members of original repeat pair \(j\), so \(q_j\) is its first proper representative in reflected chronology. Let \(B_j=b_{q_j}+b_{p_j}\), and write the actual relation
\[
                  \eta_j A=B_{j0}^{\rm row}\eta_0+
                          B_{j1}^{\rm row}\eta_1+\lambda_j\beta,
                      \qquad  \beta=(Ybw)^{\mathsf T},
\]
for their actual repeat differences. The genuine \(D_3\) has first component nonzero, \(\lambda_1\ne0\), and is localized first exactly when \(\lambda_0=0\).

## 1. An early other-head singleton at the second live pole

At a live second pole, both its actual head classes are genuinely weighted and nonzero, by the regular-pole guard. The second class not containing the repeat has one original raw row because both invariant dimensions are already spent by the actual two repeat pairs. Suppose that singleton occurs before the third distinct reflected proper event. Its genuine \(D_3,D_4\) entries vanish because they are local and the singleton is outside their repeat support. The true weighted proper reads can only use the clocks \(y_0,y_1\) so the exact recurrence there is
\[
               D_{4,i}=(y_0+y_1)D_{3,i}
                                   +b_i y_1^3(y_1-2y_0)/12.
\]
Since \(b_i\ne0\), this forces \(y_1=2y_0\), independently of whether the second repeat partner has occurred.

The true first-clock return recurrence from the [completed-second fold](../dirk14-width-twenty-unmarked-three-masks-rank-two-completed-second-fold/README.md) now applies with this exact doubling. If \(B_0\ne0\), its earlier physical repeat partner cannot occur before the third event in reverse, since summation would force \(y_0=2y_1\); also no weighted other-head singleton at the first clock can occur before that event, by its same zero \(D_3,D_4\) argument. If \(B_0=0\), the first clock is off-pole and its folded weight cancels. Hence the first clock contributes no retained \(\beta E\) before the third event. The early second-head singleton does contribute a retained coefficient with nonzero relative head and ordinary weight, so the rightmost retained \(\beta E\) clock is the second proper label. When \(D_3\) is localized first, the sole nonzero weighted target has that label. The actual grade-four fold criterion gives a causal 18-stage fold, impossible by the established real width-nineteen result.

The same geometry gives a direct exact read on the singleton. Its earlier weighted first-clock tap is \(b_{q_0}(\eta_0 A)_i\): if \(B_0=0\) use the opposite original weights, and otherwise there is only the \(q_0\) raw weight before the third event and its partner is physically too early to tap this row. Neither repeat difference lives at this singleton, so \((\eta_0 A)_i=\lambda_0 y_1 b_i w_i\). Now \(D_3=0\) there, \(y_1=2y_0\), and the actual two-label formula give \(b_{q_0}\lambda_0w_i=2/3\).

If the second repeat completes before the third event as well, its repeat pool is nonzero and the [completed-second moment sum](../dirk14-width-twenty-unmarked-three-masks-rank-two-completed-second-fold/README.md) independently gives \(b_{q_0}\lambda_0w_{q_1}=2/3\). But \(w_i,w_{q_1}\) are the two distinct actual pole heads. Contradiction. Thus the two retained second-pole rows cannot both occur before the third proper event, even when neither component of \(D_3\) is zero.

## 2. Two genuinely interposed partners: a finite quadratic without a fitted moving head

Assume both partners \(p_0,p_1\) occur strictly after the first weighted \(y_2\) row in reversed order (strictly earlier in original physical order), and no other original nonzero-weight proper rows precede \(y_2\) except \(q_0,q_1\). Denote the actual third row by \(i\). Its proper clock \(y=y_2\) and ordinary weight \(b_i\) are nonzero. At the \(i\)-th original column, both partner rows \(p_j\) have zero entry by original triangularity, and no local repeat covector has a coordinate at this new clock. Thus
\[
                           A_{q_j,i}=(\eta_j A)_i=\lambda_j\,y b_iw_i .
\]
Writing \(a_j=b_{q_j}\lambda_j\), \(a_1\ne0\), the two genuine older weighted taps are \(a_j y b_iw_i\). If \(w_i=0\), both would vanish, and the exact \(D_2=0\) would force its diagonal to be \(y/2\), producing \(D_{3,i}=b_i y^3/6\ne0\), contradiction since \(D_3\) is local at the earlier clocks. Hence this actual head is nonzero, including if this third clock is a live pole.

On this actual new row \(D_2,D_3,D_4\) vanish. Evaluate the true degree-three scalar probes \(X(X-y_1)(X-y)\) and \(X(X-y_0)(X-y)\) against the weighted inputs. They kill the other old proper label and the physical diagonal. Consequently
\[
\begin{aligned}
 12 a_0 y_0(y_0-y_1)(y_0-y)w_i &= y^2(2y_1-y),\\
 12 a_1 y_1(y_1-y_0)(y_1-y)w_i &= y^2(2y_0-y).
\end{aligned}
\]
Eliminate the actual head, without dividing by a scalar denominator or a possibly vanishing coefficient \(a_0\). The necessary quadratic is
\[
    a_0 y_0(y_0-y)(2y_0-y)+a_1 y_1(y_1-y)(2y_1-y)=0.
\]
It is not identically zero: the two monic quadratics have different linear coefficients because \(y_0\ne y_1\), and \(a_1y_1\ne0\). So there are at most two candidates for the third proper clock after fixing the genuine earlier data, with the original two exact head equations still required. In particular \(y\ne2y_0\) by the second head equation and the already paid nonzero head.

If \(D_3\) is localized first, \(a_0=0\), and \(y=y_1\) is not a third distinct clock. Thus \(y_2=2y_1\). If the first clock is off-pole and the second and third clocks are live poles, the needed hypothesis about earlier weighted rows is automatic for a surviving localized-cubic tableau: the first clock has no alternate head row; an early second other-head singleton is excluded by §1; and both repeat partners were assumed interposed after third. But the reflected labels \(y_1,y_2\) are fixed Gaussian roots, so the exact no-doubling determinant rules out \(y_2=2y_1\). This closes that genuine interposed chronological subcase without treating physical chronology as numerical ordering.

## Replay

Both exact modes check the moment elimination, nonzero head condition through its coefficient and nonzero quadratic, and the two-head contradiction. The literal stage and weight facts, causal fold and fixed Gaussian coprimality are pinned.
