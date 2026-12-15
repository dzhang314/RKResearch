# A repeated fourth living receiver is impossible

**Result.** In the real width-19 earlier-localized aligned ERK12 chart with seven distinct living stages including the literal origin, \(F_6\) wholly raw, use the rank-one-head hypotheses of the [four-core Hermite gate](../ERK12-FOUR-CORE-HERMITE-GATE.md) and \(\dim E_7\le15\). In the causal comparison, the first proper living stage cannot be the fourth post-origin row with the same label as its immediate predecessor. No calibration is needed.

First remove the raw latest support \(p\) of \(\sigma\) by the [one-coordinate comparison](TWO-HEAD-LIVING-ORIGIN.md), using only the projection identities there, not its rank-two count. The strict matrix retains living stages and all models used below; the true annihilator of projected \(E_6\) is \(h_*P_3(C)\) after this removal, with \(h_*=hS_*\). Next make the Hermite comparison removing the four raw pivots of \(U\); write \(B,\epsilon\) for its strict matrix and seed. It has seven living and seven raw positions. The final projected \(E_6\) has dimension ten, annihilated exactly by \(\bar hP_3(C)\), where \(\bar h=h_*S_U\): \(h_*P_3(C)\) kills \(U\), and \(S_U\) inserts zeros. For the same reason \(\bar hP_2(C)\) annihilates projected \(E_7\), of dimension at most eleven. On living sites \(\bar h=h_*\). The last four proper living labels have nonzero \(\bar h\) by the [reflected quartic guard](NONLIVING-ADJOINT-CUTS.md#2-class-indicators-and-a-reflected-hull-obstruction) on their indicators. Thus projected \(E_6\) is onto on any prefix strictly before the second proper living site, since no nonzero annihilator is supported there. The first six post-origin retained positions are before physical \(p\) since at most four core pivots intervene.

Suppose the first four post-origin rows are three raws and the first proper living site at clock \(s\), repeated from the third raw. In fact the first three raws have distinct nonzero clocks and nonzero seeds. To see this directly, take the earliest failure among the three. On those initial rows the restrictions of projected \(F_6\) are spanned by the primitive residuals \(T(P')\) of the gate, with \(P\in X^2\mathcal P_4,\ P'(1)=P'(r)=0\) using the first two distinct nonzero visible labels normalized as in the gate. They exist since all living seeds are one. Up to the failing row each residual is just the seed times \(P\) of the clock, as the predecessor derivative reads vanish. The scalar columns are also seed times their values. A zero seed, zero clock or repeated label would contradict the just-proved prefix surjectivity. Call the labels \(1,r,s\). They detect projected \(F_6\) bijectively by the gate.

The four raw positions after this receiver have nonzero \(\bar h\) and distinct labels. Indeed prescribe arbitrary values at the last four proper living sites and zero on the other three living sites by a scalar polynomial of degree at most six. Clear the three raw reads by projected \(F_6\), which is wholly raw. The four living contributions to \(\bar hP_3(C)\) have rank four as the prescribed values vary, so their cancellation requires rank four on the four later raws.

Set
\[
    Q=X(X-1)(X-r)(X-s),\quad u=B\epsilon Q(c),\quad v=B\epsilon (XQ)(c).
\]
These columns have models \(G=JQ,\ H=J[XQ]\) through grade six by the Hermite lift rule. They vanish through the row \(e\) immediately following the first receiver, since their inputs vanish through the receiver. On all living sites they are exact by rawness of \(F_6\); hence \(G(s)=H(s)=0\). Now \(J^2Q=XG-H\) has triple zeros at \(0,s\) and leading term \(X^6/30\), giving
\[
     J^2 Q=X^3(X-s)^3/30.
\]
Thus \(e\) cannot be living.

The grade-seven pure \(D=v+Bu-Cu\), by \((XG)'=XQ+G\), vanishes through \(e\). Its living reads vanish everywhere: its five ordinary moments through degree four are zero by the paid grade \(7+4=11\), it already vanishes at the origin and first living receiver, and the remaining five living labels are distinct with nonzero weights. Its only possible support is the three remaining raws; \(\bar hP_2(C)\) therefore kills it only if \(D=0\). At the next row \(f\), strictness gives \(v_f=c_fu_f\), so \(J^2Q\) likewise forbids \(f\) living. But \(e,f\) are then distinct raw labels, and \(v_f=c_e u_f\) since only the \(e\)-input can contribute. Thus both columns vanish through \(f\).

Projected \(E_7\) supported after \(f\) has dimension at most \(11-7=4\) by prefix surjectivity. It contains the terminal axis and \(u,v,Cu,Cv\). On the last four proper living nodes the four latter columns have independent reads: after division by \(X^2(X-s)^2/30\), the models \(G,H,XG,XH\) are
\[
      3(2X-s),\quad X(5X-2s),\quad 3X(2X-s),\quad X^2(5X-2s),
\]
a basis of \(\mathcal P_3\) since \(s\ne0\). The terminal axis adds a fifth dimension, impossible.
