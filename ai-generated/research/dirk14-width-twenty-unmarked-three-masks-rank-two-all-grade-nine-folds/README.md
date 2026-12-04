# The causal suffix criterion governs every grade-nine-preserving two-pair merge

**Exact characterization.** In the actual cleared three-mask, real ordinary width-twenty order-14 rank \((e_6,e_7,e_{11})=(13,14,20)\), take \(f_4=4\), nonzero ordinary moving coupling, \(k=2\), and a singleton exterior terminal. Remove the physically later member of each of the two genuine repeat pairs and keep original physical order on the retained indices. Consider **any** lower triangular retained matrix and any ordinary output weights that preserve the actual retained stage vectors through grade nine. For the resulting tableau to have order fourteen, its weights must be the ordinary merged weights, and its matrix must belong to the original causal \(\beta\) rank-one compensation family. Consequently existence of any such merge is exactly the [physical causal suffix criterion](../dirk14-width-twenty-unmarked-three-masks-rank-two-fold-suffix/README.md), not just existence in a proposed Ansatz. A successful merge contradicts the real width-nineteen exclusion. This does not rule out transformations changing the actual retained grade-nine vectors or changing the physical retained order.

Use the actual repeat matrix \(\eta\) and substitution \(E\), deletion \(\pi\), and \(P=E\pi=I-Q\eta\) from the [compensated fold](../dirk14-width-twenty-unmarked-three-masks-rank-two-compensated-fold/README.md). Put
\(\alpha=(bw)^{\mathsf T}\), \(\beta=(Ybw)^{\mathsf T}\) with \(Y=I-C\). The true row equation is \(\eta A=B\eta+\lambda\beta\) with \(d^{\mathsf T}\lambda=0\) for \(D_3=d^{\mathsf T}\eta\). The group is at a literal singleton terminal, where \(\alpha_s\ne0\) and \(\beta_s=0\).

## 1. A genuine degree-ten product detects the ordinary moving row

We first prove that \(\alpha\) is nonzero on some linear combination of rooted sums of good low-grade inputs: both factors in each such product have grade at most six, and the product has grade at most ten. These products are therefore unaffected under **any** merge preserving the actual stage vectors through grade nine, even though arbitrary grade-ten trees need not be preserved.

Use the true moving numerator \(T\ne0,\ \deg T\le1\) and the actual effective barycentric coefficients \(\theta_\xi\) on the exterior numerical clocks, as in the [uniform live-pole cut](../dirk14-width-twenty-unmarked-three-masks-live-pole-uniform-ranks/README.md). Write \(\delta\) for the number of live poles. Every pole is varying and regular, and there are \(n=15-\delta\) effective labels, with actual \(\theta_\xi\) proportional to \(1/V'(\xi)\) for their monic node polynomial \(V\). This includes \(\delta=0\). Their genuine first head moment is \(\sum_\xi \eta_i w_i=\theta_\xi P_*(\xi)\), both at a repeated denominator root and away from it. Here \(P_*\) has degree \(7-\delta\); \(S_*\) has degree \(\deg S-\delta\).

If \(\deg T=1\), use the true product \(w\odot c^{\odot6}\). Its \(\alpha\) value is
\[
         \sum_i b_iw_i^2 c_i^6
                        =\sum_\xi \theta_\xi P_*(\xi)T(\xi)\xi^6 .
\]
The invariant core of \(bw\) drops out because it annihilates the true group head, and all mask values are zero. The polynomial on the right has degree \(14-\delta=n-1\) with nonzero leading coefficient, so the exact barycentric moment is nonzero.

If \(T\) is constant, use the actual \(bw\) square residual
\[
                  S_*Z-P_*^2T=V_{\rm off}W
\]
with nonzero constant \(W\) by the no-kernel theorem at \(k=2\), and \(V_{\rm off}\) the polynomial of its \(15-2\delta\) actual off-pole clocks. Since \(\deg(P_*^2T)=14-2\delta\), the identity forces \(\deg(S_*Z)=15-2\delta\). The two genuine cube moments gave \(\deg Z\le n-3=12-\delta\); hence \(\deg S=3\) and \(\deg Z=n-3\) exactly. Now
\[
                     \sum_i b_i w_i^3c_i^2=\sum_\xi\theta_\xi Z(\xi)\xi^2
\]
is again nonzero by its degree-\((n-1)\) leading coefficient. This is the \(\alpha\) value on \(w\odot (w\odot c^{\odot2})\), whose two factors are genuine grade-four and grade-six vectors. This proves the requested detection in both cases, without a nonvanishing value assumption on a regional tableau parameter.

## 2. An arbitrary stage-preserving merge has at most a terminal extra mode

Every assumed retained stage vector through grade eight is \(\pi\Phi_t(A)\). Applying the proposed retained matrix \(\widetilde A\) to such a vector must give \(\pi A\Phi_t(A)\) because its unary extension is still within grade nine. The baseline \(\pi A E\) gives the same result, since \(E\pi\Phi_t(A)=\Phi_t(A)\) on these actual equal pairs. Therefore the rows of \(\widetilde A-\pi A E\) annihilate the true retained \(E_8\) data. This annihilator is \(M_5/U_r\) via the restriction \(r\mapsto rE\). It lies in the actual \(\alpha,\beta\) plane, includes \(\beta E\), and can be one- or two-dimensional by the rank bounds. Consequently every proposed matrix has the form
\[
                \widetilde A=\pi A E+\bar z\,\beta E+\bar u\,\alpha E .
\]
The \(\alpha\) term is absent if the quotient has dimension one. In either case its only possible physical support is the terminal row, since \(\alpha E\) has nonzero terminal column while \(\beta E\) has zero there. No other term can cancel a forbidden above-diagonal entry in that column. Hence the true \(\bar z\) must obey the very same retained causal \(\beta E\) rightmost-column rule.

Similarly the difference between proposed output weights and \(\bar b^{\mathsf T}=b^{\mathsf T}E\) annihilates the true retained \(E_9\) data because those stage vectors agree and the low ordinary moments must remain exact. Its row space is \(M_4/U_r\), contained in the line of \(\alpha E\). Thus the only potential change is \(\sigma\alpha E\). Evaluate the genuine unchanged product from §1, whose individual factors are preserved and whose order is at most eleven. Its original full vector is already constant on both literal equal pairs, and the modified product is therefore exactly its retained restriction. The ordinary weights \(b^{\mathsf T}E\) give its true original value; the extra weight would change it by the nonzero \(\alpha\) value times \(\sigma\). Thus \(\sigma=0\). Exact weight retention follows from order, rather than being an assumption.

## 3. The extra terminal mode cannot repair any of the moments

Lift \(\bar z,\bar u\) by \(E\), write \(u=u_s\mathbf e_s\), and put \(v=Q\lambda-z\). The actual first difference on unary extensions of grade-nine inputs is \(v\beta\Phi_t-u\alpha\Phi_t\). Rooted sums with \(c^{\odot j}\), \(0\le j\le3\), are between unchanged companions and this high factor; they are elementary weights within order fourteen. Exactness therefore requires as linear functionals on \(E_9\)
\[
                  (b^{\mathsf T}C^jv)\,\beta
                         =b_s u_s\,\alpha .
\]
Here \(c_s=1\) for the supported \(u\). The restriction of \(\beta\) to \(E_9\) is nonzero, and cannot be a nonzero multiple of the restriction of \(\alpha\): such a relation would put a moving component outside the genuine \(M_4\) line into \(M_4\). Hence all four scalar moments of \(v\) vanish in either case (\(\alpha|_{E_9}=0\) or not).

Now take the actual unchanged positive-grade product from §1 and its unary extension (grade at most eleven). Its input is exactly unchanged since both companion vectors are preserved. The elementary weight difference is \(b^{\mathsf T}v\,\beta\Phi-b_su_s\,\alpha\Phi\), with the same linear identity for each term of the product combination. The first coefficient is zero already, while \(b_s\ne0\) and the detected \(\alpha\Phi\ne0\). Thus \(u_s=0\) too. This kills the extra terminal mode and proves that the original four-moment rank-one family actually exhausts all grade-nine-preserving physical merges. Its previously proved necessary and sufficient causal suffix criterion therefore applies as stated. A feasible correction, if any, gives the genuine forbidden 18-stage tableau.

## Replay

Both exact modes check the barycentric top-degree calculations in the two numerator-degree cases and the low-factor grade budget; the repeated physical pairs, higher rooted equality and real scalar/rank inputs are pinned. This is an exact obstruction for the specified physical data-preserving merges, not an obstruction to every conceivable order-preserving transformation.
