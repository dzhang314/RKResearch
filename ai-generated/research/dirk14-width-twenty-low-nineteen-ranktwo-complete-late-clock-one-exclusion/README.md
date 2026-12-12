# A late final ordinary group cannot have clock one

## Statement

Use the normalized real order-fourteen width-twenty DIRK eight-active-clock rank-two chart. The physical extra raws are \(j_1<j_2=N\), with \(N\) the literal terminal and \(b_N\ne0\). For \(\lambda=0\), let \(r\) be the last proper zero-\(u\) group debut. For \(\lambda\ne0\), let \(r\) be the last active proper group debut. These are exactly the last proper debuts of groups with nonzero ordinary pool in their respective cases. Let \(\tau=c_r\) and \(a=c_N\).

If \(j_1<r\), then \(\tau\ne1\) and \(\tau\ne a\). In particular every late clock-one placement is excluded, regardless of the terminal clock and in both ordinary-mark branches. No conclusion is drawn here if \(r<j_1\), or what choices \(\tau\ne1,a\) allow. The unrestricted real DIRK14 stage interval remains 20–21.

## 1. The last proper group and the exact last-column moments

Since the \(r\)-group was absent by \(j_1\), the nonzero-slope polynomial \(P_1\) has root \(\tau\). Thus all active groups at numerical clocks other than \(\tau\) debuted by \(j_1\), including both origin groups. In particular at least six distinct nonzero-\(u\) proper clocks have appeared by \(j_1\), from the six proper labels different from \(\tau\). There is no other extra raw after \(j_1\) except \(N\).

Let \(G_r\) be the group of \(r\), with nonzero ordinary pool \(B\). From \(r\) onward any nonzero raw weight belongs to \(G_r\) or to the terminal group: other groups first appearing after \(r\) have zero ordinary pool, and a nonzero raw from such a group can be present only if it has a later same-group extra, namely \(N\). An earlier group cannot contribute a new raw other than \(N\) without spending another extra. This description accounts for the possibility of a late zero-pool terminal representative with raw weight \(-b_N\); it does not set that raw weight to zero.

If \(a=\tau\), all raw weights at or after \(r\) have clock \(\tau\). The actual \(D_1=0\) gives \(b^\top A\mathbf1_{G_r}=(1-\tau)B\); \(A\mathbf1_{G_r}\) is zero before \(r\) by causality. The actual \(D_2\) lies in \(M_2\subset L\), so it kills the group indicator. Therefore
\[
 b^\top(I-C)A\mathbf1_{G_r}=(1-\tau)^2B/2 .
\]
The left side also equals \((1-\tau)b^\top A\mathbf1_{G_r}=(1-\tau)^2B\). Since \(B\ne0\), this forces \(\tau=1\). But \(a=\tau=1\) in the stated chronology is already excluded in both branches by the earlier-recipient fold. Hence \(a\ne\tau\).

For \(a\ne\tau\), \(G_r\) is singleton, so \(b_r=B\). Write \(i\) for the earliest raw of the terminal group. With
\[
 Z\coloneqq b_N(a_{N r}-a_{i r}), \tag{1}
\]
the exact \(D_1,D_2\) evaluations on \(\mathbf1_{G_r}=e_r\) are
\[
 B a_{rr}+Z=(1-\tau)B,\qquad
 (1-\tau)B a_{rr}+(1-a)Z=(1-\tau)^2B/2. \tag{2}
\]
Indeed if \(i<r\), its tap \(a_{i r}\) is zero by chronology. If \(i>r\), the terminal group has zero ordinary pool and consists of precisely \(i,N\), with \(b_i=-b_N\). It is a zero-pool group because no nonzero-pool proper, origin, or other group is newly present after \(r\). Since \(a\ne\tau\), \(i\ne r\). Equation (2) accounts for the exact raw output in all cases. It gives \(Z=B(1-\tau)^2/[2(a-\tau)]\). In particular, for the remaining \(\tau=1\) case, \(a_{rr}=0\) and
\[
 a_{N r}=a_{i r}.
\]

## 2. The final active raw before the terminal

Now suppose \(\tau=1\) and hence \(a\ne1\). Take \(t=r\) unless \(\lambda=0\) and the live nonzero-\(u\) peer at clock 1 first appears later than \(r\), in which case take \(t\) to be that live peer's raw. It is the final active raw strictly before \(N\): all other active classes have already debuted by \(j_1\) and there are no other extras. In the peer case \(t\) is singleton, as the extras are \(j_1\) earlier and \(N\) at a different clock. Its ordinary weight is zero. Evaluating \(D_1\) on \(e_t\), the only possible actual weights after \(t\) are those of \(N\) and possibly its own earlier representative \(i\); if \(i>t\) then \(b_i=-b_N\), and otherwise \(a_{i t}=0\). Thus \(b_N(a_{N t}-a_{i t})=0\). The preceding paragraph gives the same equality if \(t=r\). In all cases
\[
 a_{N t}=a_{i t}. \tag{3}
\]

Any inactive raw after \(t\) other than \(N\) and \(i\) would be an inactive singleton debuting after six distinct proper nonzero-\(u\) clocks, since \(j_1<t\). The late inactive fold eliminates such singletons. Thus the only possible raws after \(t\) are \(N\) and possibly \(i\), in the latter case an inactive representative. If \(i<t\), equation (3) and causality give \(a_{N t}=0\). If \(i>t\) and the common tap in (3) is zero, then both later taps are zero as well. In either situation the column of \(t\) is zero off its own row: all earlier rows have no tap by triangularity and every later raw was just accounted for. Its diagonal need not be removed for this argument.

## 3. Removing a common tap into the late inactive pair

The remaining possibility has \(i>t\), both later raws \(i,N\) in the same inactive class \(I\), and a shared tap \(h=a_{i t}=a_{N t}\). The invariant-mask theorem gives \(A\mathbf1_I\in\mathbb R\mathbf1_I\); its four-live-clock hypothesis holds already by \(j_1\). The group has zero ordinary pool.

There is a row \(\ell^\top\) supported on \(t\) and earlier active raws with \(\ell_t=-h\) and \(\ell^\top E_5=0\). To see this, take the two physically earlier active representatives at each of the seven other active numerical labels (origin and six proper labels). At each label the two values of \(u\) are distinct. The active trace of a genuine \(E_5\) vector has the form \(p(c)+u q(c)\), with \(\deg p\le5,\deg q\le1\), by \(F_5=\mathbb Rg+u\mathcal P_1(C)\) and \(g=0\) on the active set. If that vector vanishes at the fourteen earlier representatives, subtracting the two values at each label gives \(q=0\) there, then \(p=0\) there. Both polynomials are zero, so the vector also vanishes at \(t\). Therefore evaluation at \(t\) is in the linear span of those earlier evaluations on \(E_5\). Scaling one such relation sets \(\ell_t=-h\); all other coefficients are on the specified earlier raws.

Keep \(b\) and replace \(A\) by
\[
 \bar A\coloneqq A+\mathbf1_I\ell^\top . \tag{4}
\]
Both I raws follow the row support of \(\ell\), so (4) is still lower triangular. It zeros the two taps from \(t\) and affects no other row. The invariant indicator is maintained because \(\ell^\top\mathbf1_I=0\) (disjoint supports). Also all true rooted weight vectors through grade six are unchanged: induct on the tree, using \(\ell^\top E_5=0\) at any extension in that grade range and exact lower products. In particular its clock and \(C(2)\) are unchanged.

For every true rooted weight vector through grade thirteen, its new value differs from the original by a multiple of \(\mathbf1_I\). Extension maintains this by \(A\)-invariance of \(\mathbf1_I\) and because the correction has image in that line. Every changed positive-grade factor has grade at least seven, so no product of total grade at most thirteen can have two changed factors. If one is changed, all remaining factors have total grade at most six and their actual values are unchanged and constant on \(I\) (the group is constant on genuine \(E_{10}\)). Their product hence multiplies the changed factor's difference by a scalar on \(I\). Grade zero, the unit, is unchanged. This proves the induction. The ordinary pool of \(I\) is zero, so all elementary weights through order fourteen are unchanged.

The normalized ingress is also preserved, not just the output. For all degrees through six the genuine forward vectors and pure differences are identical. For \(6\le d\le13\), both old and new \(F_d\) contain the same genuine grade-six indicator \(\mathbf1_I\), and all corresponding pure differences differ by its multiples because the clocks are fixed. Hence the full \(F_d\) spaces agree, as do \(E_d\). The reflected spaces used by the terminal theorem, obtained from the genuine forward spaces by annihilators, agree as well. The full group traces, \(u\), \(g\), \(K\), the two-dimensional \(L\), the signed support and actual ordinary pools are unchanged. This pays the normalized hypotheses of the terminal theorem after the modification and will preserve them under a simultaneous physical permutation. In the modified tableau the entire column of \(t\) vanishes away from its own row: the only later possibilities \(i,N\) were zeroed and earlier taps were already zero.

## 4. Moving the sink to the terminal position

Use the original or modified tableau as appropriate. Moving \(t\) to the end while preserving the order of all other raws is a valid simultaneous row/column permutation. The only potential forward references would be taps into \(t\) from former later raws, whose entire off-diagonal column entries are zero. The row at \(t\) remains causal, including its own diagonal. The literal first raw is not affected, since \(t>j_1\). Actual weight vectors are permuted in the same way, and the full normalized trace classes, ranks, scalar and signed pools, pure bands and reverse ingredients are preserved under relabeling. If \(t\) was the unweighted live singleton, the now terminal stage with \(b_t=0\) deletes, contrary to the real width-nineteen audit. If \(t=r\), its weight is the nonzero pool of its singleton and the normalized terminal theorem forbids a singleton at the literal terminal. This completes the exclusion with \(\tau=1\).

## Direct immutable pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-terminal-one-earlier-recipient-fold	826f9da824e076a473577926334b4dc2f61d47a03d6f78fc8089e5fdf919811d
dirk14-width-twenty-low-nineteen-ranktwo-late-inactive-physical-fold	07926afc707bdb48c9befda35091eed47efc15e786ba169429863db30f16d432
dirk14-width-twenty-low-nineteen-ranktwo-surplus-slopes-and-terminal-chronology	5016a509e6fa75b2afb12a1e213aaa813a9c4050c495d42e9a28038f793fe71d
dirk14-width-twenty-low-nineteen-eight-ranktwo-groups-and-first-five	63e41cf10ba99aa4ba54b27ce3ae18a618ccd9dafebd8c39ccec2a604e58fb97
dirk14-width-nineteen-original-complete-audit	43323ed1cf99d86771d62780df39e71ddb2169d1225ed95905495074c63124ff

This is a written proof, with no arithmetic or Lean run.
