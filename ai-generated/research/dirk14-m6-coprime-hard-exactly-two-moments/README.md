# Two intervening stages force a fixed quartic in the hard DIRK14 case

Retain the [hard coprime six-abscissa hypotheses](../dirk14-m6-coprime-hard-two-intervening/README.md). Suppose exactly two signed stages, at clocks \(x,y\) in physical order, lie between the first exceptional stage \(\tau_1\) and the clean stage \(r\). The weighted origin precedes \(\tau_1\), and \(\tau_1,x,y\) are physical rows 8, 9, and 10. The diagonal at \(\tau_1\) is nonzero, both intervening diagonals vanish, and \(A_{yx}=0\). This is a necessary restriction, not an exclusion of the exactly-two case. The unrestricted DIRK14 interval remains 20–21.

## 1. Use the same first-entry test on two grades

The [shared commutator calculation](../../PROOF-CORE.md#1-where-a-defect-first-becomes-visible) applies with \(K=CA-AC-A^2\). Every earlier off-core signed stage has \(f_i=P(c_i)\ne0\) by \(b_i f_i=d_i T(c_i)\), \(T\propto B\), and the nonvanishing of \(B\) there. All those clocks and the distinct exceptional clock \(\tau\) have \(h_i\ne0\) by the hard guards. Both pure axes precede \(\tau_1\).

For \(z=x,y\), repeat the grade-five affine interpolation of the [exactly-one argument](../dirk14-m6-coprime-hard-two-intervening/README.md), using the hull of the actual signed clocks before \(z\). The two anchors clear the weighted origin and the exceptional row. After clearing both axes the input first becomes nonzero at \(z\). Its commutator belongs to \(F_7\), whose quartic component is determined by five earlier distinct clocks: at least four signed clocks and the exceptional clock. This forces \(a_{xx}=a_{yy}=0\).

Let \(N_4\) be the monic polynomial with the four signed clocks before \(\tau_1\) as roots. Take the grade-five input with scalar polynomial \(XP\) from the [preceding chronology argument](../dirk14-m6-coprime-late-hard-signed-stage/README.md). Its crop through \(r\) is supported on \(\tau_1,r\), and its value at \(\tau_1\) is nonzero. The commutator is zero before \(\tau_1\), so its only possible part is a scalar multiple of \(\mathbf h N_4(C)\), by the four earlier signed values and the cleared axes. If \(a_{\tau_1,\tau_1}=0\), its entry there is zero as well, forcing the whole commutator to vanish. Then \(A\) applied to the input vanishes through \(\tau_1\), at the weighted origin by the clean law, and successively at \(x,y\): at each of these two rows the commutator equation is the difference of its clock and \(\tau\) times that first possible entry. This contradicts the previously checked nonzero clean moment difference for \(XP\). Thus the diagonal at \(\tau_1\) is nonzero.

If the weighted origin followed \(\tau_1\), the grade-four input \(P(C)\mathbf1-\mathbf f\), with axes cleared, would first be nonzero at \(\tau_1\). Its commutator belongs to \(F_6\), whose cubic component is already determined by the four earlier signed clocks. This would force the diagonal at \(\tau_1\) to vanish. Hence the weighted origin precedes \(\tau_1\), leaving \(x,y\) adjacent.

## 2. Recover the quartic from three clean moments

Define
\[
 L\coloneqq\frac{N_4(0)}{P(0)},\qquad
 R\coloneqq LP-N_4,\qquad
 \mathbf v\coloneqq R(C)\mathbf1-L\mathbf f-
                     \sum_{i\ {\rm a\ pure\ axis}}R(c_i)\mathbf e_i .
 \tag{1}
\]
Here \(L\ne0\), and the grade-four input vanishes before \(\tau_1\). The same four-clock detector in \(F_6\) gives \(K\mathbf v=0\). Because the exceptional diagonal is nonzero, \(v_{\tau_1}=0\), or \(R(\tau)=Lf_{\tau_1}\). At \(x\), \(v_x=-N_4(x)\ne0\). The adjacent entry of the commutator now gives
\((K\mathbf v)_y=(y-x)A_{yx}v_x\); both endpoint diagonals vanish, so \((A^2)_{yx}=0\). Since \(y\ne x\), the tap \(A_{yx}\) is zero.

On the crop through \(r\), \(A\) takes any input supported on \(x,y,r\) to the clean axis and acts there by the clean diagonal \(g\ne0\). Applying the genuine clean evaluation to \(\mathbf v\) and \(C\mathbf v\) therefore yields, with each scalar expression evaluated at \(r\),
\[
                 J^2R=gJR,\qquad J^3R=gJ^2R,\qquad J^2(XR)=gJ(XR).
 \tag{2}
\]
The advances have grades at most seven. Since \(J(XR)=rJR-J^2R\) and \(J^2(XR)=rJ^2R-2J^3R\) at \(r\), the third relation gives \(2J^3R=gJ^2R\). Hence \(JR=J^2R=J^3R=0\).

Now \(R(0)=0\), and at any earlier signed clock \(R=LP\ne0\). Thus \(R/X\) is a nonzero cubic orthogonal to \(1,X,X^2\) for the weight \(X\) on \([0,r]\), where \(r>0\). Up to nonzero scale the unique such polynomial is
\[
                  35X^3-60rX^2+30r^2X-4r^3 .
 \tag{3}
\]
Its three weighted moments vanish by direct integration, and uniqueness follows from positivity on quadratic polynomials. The argument uses the actual clean rows, not a formal moment slice. It leaves the exactly-two case open, as well as placements with fewer than four signed rows before \(\tau_1\).

An independent review checked the chronological support and the three true moment evaluations through grade seven, and recomputed the cubic moments. The pinned predecessor results are listed in PINNED.tsv. This deduction is written, not Lean-verified.
