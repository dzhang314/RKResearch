# The rank-seventeen fifth kernel fixes the four proper head amplitudes up to one linear ratio

**Necessary conditions.** Consider an actual real ordinary width-20 order-14 lower-triangular tableau in the nonzero-moving, non-\(C(2)\), cleared three-mask \(f_4=4\) cell, with \((e_6,e_7,e_8,e_9,e_{11})=(13,14,15,17,20)\), invariant adjoint rank three, no irregular poles, and a repeated exterior terminal. In the full literal same-head causal class projection, at the first four distinct proper weighted witnesses the raw head amplitudes have the form
\[
          w_i=\frac{z_i V_4'(z_i)(z_i-z_5)}{a+b z_i},\qquad i=1,\ldots,4 .
\]
Here \(V_t(x)=\prod_{i=1}^t(x-z_i)\), \(z_5\) is the fifth distinct proper witness, and \(a+bz_i\ne0\) for each of those four real witnesses. On the entire strict fifth prefix no proper numerical clock has two differently headed retained exterior classes. The original weighted origin cannot occur before the fourth proper witness if the explicitly defined quadratic tap on \(xV_3\) vanishes; in particular this excludes that placement when \(M_4\cap U\) consists of two genuine proper clock-local lines. Other origins and \(e_9=17\) cases are not excluded.

## 1. The exact fifth kernel with either origin placement

Use the [actual projection and bands](../dirk14-width-twenty-unmarked-three-masks-early-projected-origin-exclusion/README.md): \(Y=I-C\) in true reflected order, \(N\) the reflected transpose, \(U\) the actual local adjoint core, \(\alpha=bw\), \(Q=I-E\pi\), \(X\) the retained diagonal, \(B=\pi NE\), \(v=\pi b,\ h=\pi\alpha\). Projection is strictly causal: each same-head class is summed onto its **last** reflected row, never onto an earlier convenient row. Exterior classes have \(v_i,h_i\ne0\) and masks \(v_i=h_i=0\). The unique weighted origin has nonzero head. The rank-\(17\) condition is \(M_4=K+\mathbb R\alpha\), \(K=M_4\cap U\) of dimension two, but \(M_5=U+\alpha\mathcal P_1\), \(M_6=U+\alpha\mathcal P_2\), \(M_7=U+\alpha\mathcal P_3\). The actual scalar and marked budgets of that packet for \(m=5,6\) and the degree-five commutator therefore hold unchanged even though \(U\not\subset M_4\).

The scalar input \(v X V_4(X)\) vanishes on every row strictly before the fifth proper witness, including zero-base masks, every repeated observed numerical clock, and the weighted origin if present. The commutator lies in \(h\mathcal P_3\) and is zero at the four earlier distinct, genuinely nonzero heads. Therefore the polynomial multiplier is zero, and the fifth diagonal is zero by the real pivot square. This does not assume that the fourth diagonal is zero.

Apply exactly the [strict-fifth marked cut](../dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-uniform-cut/README.md#2-exact-strict-fourth-and-strict-fifth-cuts-including-the-effective-head) alone. Use \(a_\star=1\) if the unique weighted origin is absent from the strict prefix and \(a_\star=2\) if present; \(m=4+a_\star\), \(\deg P\le m,\ P\) divisible by \(x^{a_\star-1}\), and the literal input mark is \(X^{a_\star-1}h\,q\), \(\deg q\le1\). If the origin is included, the zero output there and \(JP(0)=0\) refund one factor \(x\) of the output multiplier. The strict input rank is larger than the output rank, with all charged head splits priced once, exactly as in that fifth cut; the fifth row is paid by its actual zero diagonal rather than an input constraint. Consequently \(JP=\kappa x^{a_\star}V_5\), \(\kappa\ne0\). At each proper prefix witness
\[
                         w_i q(z_i)=\kappa z_i V_5'(z_i),\qquad
                              w_i=h_i/v_i,\quad i=1,\ldots,4.
 \tag{1}
\]
One power of \(z_i\) was canceled by the effective input head in the anchored case. Every right side in (1) is nonzero because the first five proper clocks are nonzero and distinct. Thus no proper clock in the **entire** strict fifth prefix can be charged: two different head-to-base ratios there would require \(q=0\) at that clock, contrary to (1). There are no additional head-only rows, by the actual mask and pole guards. Collecting \(q/\kappa=a+bx\) and \(V_5'(z_i)=(z_i-z_5)V_4'(z_i)\) gives the claimed amplitude law and the nonvanishing of all its denominators. Its equivalent two moment conditions are
\[
                   \sum_{i=1}^4 \frac{z_i(z_i-z_5)}{w_i}\,z_i^\ell=0,
                                   \qquad \ell=0,1 .
\]
This uses ordinary barycentric interpolation of the affine \(q/\kappa\), not a head orientation or weight sign assumption.

## 2. The exact fourth-diagonal formula and a genuine \(e_9=17\) cut

The unique quadratic moving coefficient on \(NU\bmod U\) is the linear functional from the [true grade-nine kernel](../dirk14-width-twenty-unmarked-three-masks-final-weighted-mixed-reduction/README.md#3-the-extra-degree-nine-local-direction-when-e_917), with kernel exactly \(K\). Define the following literal coefficients in the original moving bands modulo \(U\):
\[
                Q_2(P)=[Y^2\alpha]\bigl(NQ(bP(Y))\bigr),\qquad
              \tau_2=[Y^3\alpha]\bigl(N(Y^2\alpha)\bigr).
\]
The orientation of \(Q\) is the physical causal choice in §1; \(Q_2\) is not a coefficient assigned after a fold. To compute the cubic projected commutator coefficient for any \(\deg P\le4\), its true original term lies in \(M_6\). In the exact correction from the prior packet only \(-\pi YNQ(bP)\) and \(+\pi N^2Q(bP)\) can contribute cubic degree. The former gives \(-Q_2(P)\); the latter gives \(\tau_2 Q_2(P)\), since \(N U\subset M_6,\ N\alpha\in M_5,\ N(Y\alpha)\in M_6\) and hence all the lower inputs give at most a quadratic. The terms with \(Q\) after application of \(Y\), \(N\) or \(NQ\) use just \(\pi NU\), also at most quadratic. Therefore the cubic coefficient is \((\tau_2-1)Q_2(P)\).

Take \(P=xV_3\), zero on the whole strict fourth prefix including any earlier origin. Since the projected commutator vanishes there, its multiplier in \(h\mathcal P_3\) is exactly \((\tau_2-1)Q_2(xV_3)V_3\). At the fourth witness indexed \(i_4\), only the diagonal of \(B\) contributes to its commutator; it is the negative diagonal squared times \(v_{i_4} z_4 V_3(z_4)\). The actual formula is
\[
                      B_{i_4i_4}^{\,2}=
                         (1-\tau_2)\,\frac{w_4}{z_4}\,Q_2(xV_3).
 \tag{2}
\]
All canceled factors \(v_{i_4},z_4,V_3(z_4)\) are nonzero. In particular \(Q_2(xV_3)=0\) makes the real fourth pivot explicit. The separate original scalar degree-four primitive of this same \(xV_3\) is in \(M_5\); its correction \(-\pi NQ(bP)\) now also lies in \(h\mathcal P_1\) by this exact vanishing. Thus the projected scalar primitive of \(xV_3\) has affine moving error. This latter conclusion does not follow just from a zero diagonal when \(\tau_2=1\); the quadratic tap is assumed zero here.

Suppose now the weighted origin precedes the fourth. The strict fourth cut with anchored \(m=5\), mark \(Xh\) times a constant, is paid by the actual \(M_6\) bands and this newly established fourth explicitness. The strict fifth in §1 is also anchored. Both use actual zero output at the earlier weighted origin to factor the extra degree, yielding \(w_i=z_i V_4'(z_i)\) after normalization by the [common strict-kernel calculation](../dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-uniform-cut/README.md#2-exact-strict-fourth-and-strict-fifth-cuts-including-the-effective-head). The scalar fourth comparison \(xV_3\) is affine by the preceding paragraph and factors at the origin; the two fifth comparisons \(xV_4,x^2V_4\) use the true \(M_6,M_7\) budgets and likewise factor there. These are precisely the equal-exponent \(a_\star=2\) comparisons already verified, with nonzero last determinant \((x-1)^2/252\) after normalizing \(z_4=1\). They give a contradiction. This pays exactly the origin-before-fourth cut under \(Q_2(xV_3)=0\), without invoking the rank-sixteen hypothesis.

Finally suppose \(K\) consists of two genuine local proper lines. Together with the repeated exterior terminal these exhaust all three actual local dimensions, so \(U=K+\mathbb R\eta_t\) and \(\eta_t\) is supported on the two exterior origin rows. Since \(P=xV_3\) is anchored, \(Q(bP)\) has zero component on the origin line and thus lies in \(K\). The genuine quadratic kernel implies \(Q_2(xV_3)=0\). Thus this specific rank-seventeen subfamily requires the weighted origin **after** the fourth distinct proper projected witness. Neither a change to original terminal weights nor merging through grade fourteen is used.

## Replay

Both exact modes check the effective exponent, affine-ratio/barycentric conditions and the separate signed fourth square coefficient. The true causal grade window, local quadratic kernel and anchored paired-root determinant are pinned mathematical parents. No width-20 theorem is asserted.
