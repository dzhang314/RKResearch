# The normalized seven-pair flag: exact mask ranks and no early pair completion

**Theorem.** Consider the normalized real twenty-stage order-fourteen tableau from the [seven-label reduction](../dirk14-width-twenty-low-fifteen-nineteen-seven-zero-pool-all-pairs/README.md). Thus full \(E_{12}\), \((e_6,e_7,e_{11})=(12,15,19)\), and seven physical opposite-\(q\) pairs with at most one ordinary weight per pair are genuine original data of the representative. The exact pure mask rank is four or five. Through the second proper retained scalar debut at rank four, or through the third at rank five, **no dirty pair can have completed**. This includes a zero-ordinary-pool pair whose retained second row is scalar-dead and the possible unweighted literal-origin pair. The statement concerns the physical chronology of the actual normalized tableau; no smaller RK tableau is assumed. Weighted exterior rows are allowed and will be counted below.

## 1. The actual mask and number of weighted raws

Define effective classes as the seven actual pairs and the six exterior singleton rows, with their physical ordinary pools. A class is unweighted if its pool is zero; by concentration this means all its individual ordinary weights are zero. Let \(z\) count zero-weight dirty pairs, \(m\) count the individual exterior weighted rows, and let \(\varepsilon\) equal one if the class containing the literal first row is unweighted, otherwise zero. Let \(K\) be the invariant space spanned by indicators of all unweighted classes except that first class. Thus
\[
                             k=\dim K=6-m+z-\varepsilon .
\tag{1}
\]
Each such class indicator is in \(E_7\), since \(M_6=q\mathcal P_4(C)\) vanishes on it. Its scalar profile is orthogonal to \(\mathcal P_6\) by the zero ordinary pool, and vanishes at zero by the actual literal first row. Hence the profile is zero and the indicator is truly in \(F_7\). Its \(q\)-weighted numerical profile is also zero. Write \(F_j^0\) for the kernel in \(F_j\) of the seven-number map \(v\mapsto (\sum_{i\in S_\tau}q_i v_i)_\tau\).

In the paid ranks there is a true \(w\in F_6\) with nonzero pair difference at every dirty label, and the \(F_6,F_7\) profile spaces are the barycentric line and its affine clock span. Thus \(\dim F_6^0=4\), \(\dim F_7^0=5\), \(F_6^0=F_5+CF_5\), \(f_5=3,f_4=2,f_3=1\). Moreover all \(F_6\) vanish at every physically weighted row. Indeed \(bf\in q\mathcal P_4\) for \(f\in F_6\); every dirty pair has an unweighted member of nonzero \(q\), so the representing polynomial vanishes at all seven distinct labels and is zero. The values of \(F_6^0\) are equal on every physical pair because the two \(q\)-entries are opposite. Thus \(F_6^0\) is supported on the unweighted classes, constant on each, and vanishes at the class containing the literal first row. We conclude
\[
                        F_6^0\subset K\subset F_7^0,
                   \qquad k\in\{4,5\}.
\tag{2}
\]
The actual number of ordinary weighted raws is \(7-z+m=13-k-\varepsilon\), so it is \(8-\varepsilon\) or \(9-\varepsilon\). This count does not identify exterior classes sharing a clock. If the count equals seven, exact ordinary degree-thirteen quadrature requires seven distinct weighted clocks by the positive scalar square. Their monic hull is then orthogonal to \(\mathcal P_6\), making them the seven proper Gauss clocks.

## 2. The two possible low mask flags

For \(k=4\), \(F_6^0=K\) and \(F_5\) is a hyperplane therein; choose its annihilating row \(\lambda\) on the four indicator coordinates. Since the original \(F_5\) is not invariant and \(F_4,CF_4\subset F_5\), the exact cut is \(F_4=\ker(\lambda,C\lambda)\) on \(K\), where clock action on a row means multiplication by the clock on the corresponding indicator. The support of \(\lambda\) uses at least three distinct clocks: one would make \(F_5\) invariant, and two would make \(F_4\) invariant, both excluded by the actual incoming or outgoing one-step detectors. Thus \(F_3=\ker(\lambda,C\lambda,C^2\lambda)\) by the two actual inclusions from \(F_3,CF_3\) into \(F_4\). In the three-clock case this is an invariant line. In the four-clock case all four indicator clocks are distinct and every entry of its head is nonzero, by the Vandermonde nullspace.

For \(k=5\), write \(U=F_6^0=\ker_K\alpha\) for a nonzero row on the five mask classes. If \(U\) is invariant, \(\alpha\) is supported on a single numerical clock. Otherwise \(F_5=\ker_K(\alpha,C\alpha)\), by the actual inclusions and rank. Two support clocks for \(\alpha\) would make \(F_5\) invariant, so there are at least three. Similarly \(F_4=\ker_K(\alpha,C\alpha,C^2\alpha)\); three support clocks would make it invariant, so there are at least four. Therefore \(F_3\) is the rank-one kernel of the first four \(\alpha\)-powers. Four support clocks give an invariant line; five force distinct mask clocks and a nonzero cubic head at every indicator. The noninvariance tests used here are the true compensated incoming/outgoing degree-four and degree-five tests in the [prior rank argument](../dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization/README.md#1-what-the-actual-ranks-pay). This classification concerns actual support, not pooled values of the row \(\lambda\) or \(\alpha\).

## 3. Prefix mask compensation and first possible completion

Remove the earliest pivot of each \(K\) class by the causal block-indicator projection. Denote the resulting reduction by \(\pi\) and the retained scalar base by \(\beta=\pi\mathbf1\); this reduction commutes with the clock. At every unmasked raw \(\beta=1\), and at the retained second raw of a masked dirty pair \(\beta=0\); there the projected head is the difference of the two \(w\)-values, so is nonzero. The scalar moments survive since the omitted indicators are ordinary-weight-zero. In particular there are enough distinct nonzero retained base-live clocks for the following tests, by the positive scalar square.

For an actual physical prefix ending at a retained detection, let \(Q_{\rm pre}p\) denote the sum of the genuine mask indicators with earliest physical pivot in that prefix, each multiplied by the scalar value \(p\) at its clock. In particular a mask whose earlier peer is in the prefix is placed on its **whole** class even if the later peer is after the prefix. When \(p\) vanishes at zero and each proper retained base-live clock in that prefix, the actual input \(p(c)-Q_{\rm pre}p\) is zero on the entire prefix. Every earlier masked physical entry has been cleared, and the remaining earlier active scalar entries are its true roots. Thus its actual \(A\)-output is also zero throughout that prefix. If \(Q_{\rm pre}p\in F_j\) and \(\deg p\le j\), the vector
\[
                      A\bigl(p(c)-Q_{\rm pre}p\bigr)-Jp(c)
\]
is genuinely in \(F_{j+1}\) by the real \(F_j\) advance and scalar primitive law. Its projected values on the retained prefix are exactly \(-\beta\,Jp\): both the actual retained row and any earlier mask pivot used in its projection have zero \(A\)-output. This argument does not claim that a compensated projected array is an ordinary smaller tableau.

**Rank five.** Let \(a,t,u\) be the first three distinct proper retained base-live clocks in chronological order, and \(V_3(x)=(x-a)(x-t)(x-u)\). On the family \(xV_3\mathcal P_2\), impose \(\alpha(Q_{\rm pre}p)=0\) in that specific prefix, so \(Q_{\rm pre}p\in U=F_6^0\subset F_6\). The three primitive values have rank three on the entire family, because their joint kernel gives four distinct double roots in degree at most seven. After the one linear cut they still have rank at least two. Yet their projected discrepancy is in \(\pi F_7=(\pi w)\mathcal P_1\), since the profiles of \(w,Cw\) span the true two-dimensional quotient by \(K=F_7^0\).

If an unmasked dirty pair is complete in this prefix, its two projected discrepancies are equal: the two actual base entries are one at the same numerical clock. Their unequal heads force the affine multiplier to vanish at that label. If a masked dirty pair is complete there, its retained head-only coordinate has \(\beta=0\) and nonzero projected head, again forcing the multiplier to vanish at the label. This puts the three evaluations in a line, too small. It includes a completed origin pair, for which both primitive values are zero. Also \(\alpha(Q_{\rm pre}p)\) cannot be identically zero on this family, since otherwise rank three would itself be too large. Thus some pooled coefficient on the prefix mask indicators is nonzero at a clock outside \(\{0,a,t,u\}\). In the invariant \(U\) case its single missing-mask clock must be outside that set and have a physical mask pivot in the prefix.

**Rank four.** Let \(a,t\) be the first two such proper detections and \(V_2(x)=(x-a)(x-t)\). Use \(p\in xV_2\mathcal P_2\) with the one condition \(\lambda(Q_{\rm pre}p)=0\), so \(Q_{\rm pre}p\in F_5\). The two primitive evaluations have rank two on the entire family. Their kernel is the line generated by
\[
                              p_0=(x^2 V_2(x)^2)' ,
\]
by the three double roots in degree at most six and the primitive's zero constant term. After imposing the single cut the evaluations have rank at least one, and the projected discrepancy is in the single head line \(\pi F_6=\mathbb R\pi w\). Any pair completion in this prefix, unmasked or head-only, makes its common head multiplier zero by the same local comparison, impossible. The actual prefix mask functional \(\lambda(Q_{\rm pre}\,\cdot)\) is nonzero on this family and must kill \(p_0\); otherwise its cut would still give two independent primitive values. Again this requires a genuine nonzero pooled prefix coefficient at some mask clock outside \(\{0,a,t\}\).

## Replay

The exact modes pin the all-seven normalization and check rank counts, true clock-block compensation, and the two primitive evaluation and nullspace claims by independent rational calculations. The chronological restrictions are the original \(A\)-triangle argument above. No elimination of both mask ranks or general stage-bound improvement is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
