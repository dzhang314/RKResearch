# A forward four-clock obstruction in the eleven-dimensional reverse hull

In the original real strict order-16 width-26 chart with \(f_8=10\), zero first reverse seed and \(\dim L_6=7\), suppose there are at most three numerical quadratic reverse seed clocks and the [reverse cyclic invariant hull](../erk16-real-rank-seven-low-long-invariant-hull/README.md) has rank eleven. Suppose the actual forward pure ranks are \(f_4=3,\ f_5=5,\ f_6=6\). Then the actual forward quadratic defect \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\) has at most three distinct numerical clocks on its nonzero physical sites. No other forward rank case or whole low-label slice is excluded.

## 1. Use the same three original primitive rows in forward order

The prior hull of rank eleven is an original \(C\)-invariant space \(\mathcal U\subset L_{10}\subset E_4^\perp\) containing \(P=E_8^\perp\). Thus it annihilates \(F_4\). In the stated pure ranks, \(f_2=1,\ f_3=2\) by the nonzero genuine quadratic defect and original strict rank growth. Write \(Q_j=\mathbf q\,\mathbb R[X]_{\le j-1}(\mathbf c)\) for the actual mark spaces of the forward defect. When its numerical clock count is at least four, \(Q_j=F_{j+1}\) for \(1\le j\le3\). Hence the true forward laws give
\[
 A Q_1\subset Q_2,\qquad A Q_2\subset Q_3,\qquad
 A\mathbf c^{\odot(m+1)}-\frac{\mathbf c^{\odot(m+2)}}{m+2}
       \in Q_{m+1}\quad(0\le m\le2).
\tag{1}
\]
The next exact original \(A Q_3\) is in \(F_5\), and \(C(A C^2\mathbf q)\in F_6\).

If exactly four forward defect clocks occur, the full \(Q_4\subset F_5\) is invariant of rank four. Its actual outgoing degree-five primitive gain of three into \(F_6\) contradicts \(f_6=6\). Thus a larger clock count is at least five, so \(Q_4,Q_5\) have their full ranks.

In that case the [fourth-surplus causal Newton event proof](../erk16-real-fourth-reverse-surplus-localized/README.md#1-the-required-physical-event) applies in forward physical order, with \(A,C,\mathbf1,\mathbf q\) in place of \(N,Y,\mathbf b,\mathbf d\). In detail:
* Normalize the actual target \(\mathbf c\) by \(\mathbf q\) on the physical nonzero-\(\mathbf q\) coordinates; before the first nonzero-\(\mathbf c\) offsite coordinate the same primitive identities (1) apply there. Strictness at the first nonzero \(c_i\) gives \(q_i=-c_i^2\), so the same first normalized value is \(-1/c_i\).
* The repeat consistency and the two low Newton advances use (1); the cubic interpolation operates on the first four distinct **forward** physical seed clocks. If no offsite anomaly ever occurs and either mode propagates, apply the actual ordinary functional \(\mathbf b^{\mathsf T}\) to the resulting identities \(c_i^2=-c_iq_i/a\) or \(c_i^3=-c_iq_i\). The ordinary moments are \(1/3,1/4\), whereas \(\mathbf b^{\mathsf T}C\mathbf q=2\mathbf b^{\mathsf T}CA\mathbf c-\mathbf b^{\mathsf T}\mathbf c^{\odot3}=0\) by order four. Thus the same supported-input alternative is impossible. No argument uses the ordinary weights as coefficients of the normalized input \(\mathbf c\).
* If a genuine offsite or differing-repeat anomaly appears, the same actual ratio comparison of the three primitive reads forces its clock to be the third distinct forward seed clock and shows \(A C^2\mathbf q\notin Q_5\). At offsite coordinates it uses (1) just as the reverse proof; for example the exact offsite degree-one primitive says \((A\mathbf c)_i=c_i^2/2\ne0\). All proof steps take place on the original physical tableau.

With \(f_5=5,\ f_6=6\), that same argument now gives a true \(\mathbf h_f\in F_5\) supported entirely at the resulting one clock: \(F_5=Q_4+\mathbb R A C^2\mathbf q\), and \(F_6=Q_5+\mathbb R A C^2\mathbf q\) by the ranks. The \(C\)-mark relation gives a polynomial of degree at most four times \(\mathbf q\) after subtracting a scalar multiple of \(A C^2\mathbf q\). The anomaly's offsite read or normalized repeat discrepancy identifies that scalar as its actual clock. Dividing the polynomial by \(X\) minus that clock is allowed after evaluating at the actual third seed there, so the corrected row is localized. Consequently
\[
 F_5=Q_4+\mathbb R\mathbf h_f,\qquad
                       W_7=F_5+CF_5+C^2F_5=Q_6+\mathbb R\mathbf h_f .
\tag{2}
\]
No conclusion about a pure rank above six was needed for this localization.

## 2. Use the two invariant hulls without matching their clocks

Since \(\mathcal U\) annihilates \(F_4\), it annihilates \(\mathbf q\) and all its marks. Each clock-local projection of a \(Q_6\) vector therefore lies in \(E_8\) (annihilate \(P\subset\mathcal U\)). It is anchored and has ordinary pooled mass zero: the full indicator of that group is in \(E_8\) by invariance of \(\mathcal U\) and its zero constant pairing, and \(\mathbf b\odot Q_6\subset P\) by (2) because \(Q_6\subset F_7\). The same actual scalar-pure separation used in the earlier carrier proofs puts these projections in \(F_8\). The other summand \(\mathbb R\mathbf h_f\) is already invariant and pure in \(F_5\). Thus their invariant span \(G\) is in \(F_8\), contains \(W_7\) of rank at least seven, and kills ordinary weight on each numerical block. The true outgoing forward gain four again conflicts with \(f_8-\dim W_7\le3\). This proves the claimed exclusion of four or more forward defect labels in the stated original slice.
