# The forward and reverse origins exclude rank seventeen at nonzero coupling

**Theorem (real, scoped).** Consider the original real ordinary lower triangular 20-stage order-fourteen rank window \((e_6,e_7,e_{11})=(13,14,19)\), with reverse invariant core \(U_r\) of dimension three and nonzero ordinary weighted moving coupling. Then \(\dim M_4=3\), equivalently \(e_9=17\), is impossible. This includes both possible original fourth pure ranks. The new portion of the proof is \(f_4=3\); the zero-coupling portion at \(f_4=3\) is not claimed. No premise on defect masks, terminal clock, signs, or repeated rows is used.

Grade is rooted tree size minus one. Use the true ordinary numerical and pure spaces \(E_j,F_j\), the original clock \(C\), weighted multiplication \(B=\operatorname{diag}(\mathbf b)\), and \(M_j=\operatorname{Ann}E_{13-j}\). The maximal clock-invariant subspaces of \(F_6,M_6\) are \(U_f,U_r\).

## 1. Earn the two actual clock-invariant planes at grade three

The case \(f_4=4\) is the [calibrated rank-seventeen exclusion](../dirk14-width-twenty-rank-nineteen-fourth-pure-rank-rank-seventeen-exclusion/README.md), even at zero coupling. Suppose \(f_4=3\). Since the actual moving multiplier has degree at most \(\dim U_f-\dim U_r\), nonzero coupling forces \(\dim U_f=3\) by the [forward invariant cap and actual coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md). The resulting multiplier is a nonzero constant. In the actual forward bands \(F_6=U_f+\mathbf w\mathcal P_2(C)\) and \(F_7=U_f+\mathbf w\mathcal P_3(C)\), with at least five effective numerical head labels, \(F_3\subset U_f\): any nonzero quotient polynomial of degree at most two would advance in at most three true clock steps to degree three while still in \(F_6\). The same comparison confines the \(F_4\) moving numerator to constants.

The [forward invariant-fourth exclusion](../dirk14-width-twenty-forward-invariant-fourth-exclusion/README.md) prohibits \(F_4=U_f\). Thus \(F_4\cap U_f=F_3\) of dimension two, and we can choose the actual head \(\mathbf w\in F_4\) so \(F_4=F_3+\mathbb R\mathbf w\). Since \(C F_3\subset F_4\) and \(U_f\) is invariant, \(F_3\) itself is clock-invariant.

On the reverse side, the [original third adjoint rank](../dirk14-width-twenty-rank-nineteen-local-terminal-singleton-split/README.md#1-the-genuine-third-adjoint-rank) gives \(\dim M_3=2\) and \(M_3\subset U_r\). The [invariant-fourth adjoint exclusion](../dirk14-width-twenty-rank-nineteen-invariant-fourth-exclusion/README.md) rules out \(M_4=U_r\), so \(K=M_4\cap U_r=M_3\). With \(Y=I-C\) in reflected indexing, \(YK\subset M_4\cap U_r=K\) by genuine advancement and invariance of \(U_r\). Thus \(K\) is clock-invariant. The actual \(B\mathbf w\in M_4\) has nonzero moving class by coupling. Also
\[
                                 B F_3\subset M_3=K
\]
by the genuine grade \(3+10=13\) pairing: for pure \(\mathbf f\in F_3\), the product of its zero scalar profile with the scalar profile of any \(\mathbf v\in E_{10}\) has zero elementary output. This is a true physical pairing, not a property assumed after projection.

## 2. In the forward projection the remaining pure line is at clock zero

Causally project \(F_3\) by its earliest pivot in each clock block. Write \(\pi_f,E_f,Q_f=I-E_f\pi_f\), \(A_f=\pi_f A E_f\), \(X_f=\pi_f C E_f\), \(\mathbf v_f=\pi_f\mathbf1\), and \(\mathbf h_f=\pi_f\mathbf w\). All these maps concern the original forward chronology. The retained scalar functional is \(\ell_f=\mathbf b^{\mathsf T}E_f\). With \(X_f\pi_f=\pi_f C\), exact scalar quadrature is preserved through degree thirteen:
\[
 \ell_f\bigl(\mathbf v_f\odot P(X_f)\bigr)=
 \mathbf b^{\mathsf T}(I-Q_f)P(\mathbf c)=\int_0^1 P(x)\,dx.
\]
Indeed \(Q_fP(\mathbf c)\in F_3\) is pure. The projected operator is lower triangular; no stage deletion that preserves full order is claimed.

Write \(JP(x)=\int_0^xP(t)\,dt\). For \(\deg P\le3\) the true forward scalar discrepancy belongs to \(F_4\), and its projection correction \(-\pi_f A Q_fP(\mathbf c)\) also projects from \(F_4\) because \(AF_3\subset F_4\). Thus the projected discrepancy lies in the **constant** line \(\mathbb R\mathbf h_f\) for all cubics. Choose the first two distinct nonzero **base-live** clocks \(a_f,b_f\), i.e. the first rows with the corresponding label and \((v_f)_i\ne0\), in actual retained order. They exist by the projected positive square moments. If no base-live origin precedes the second witness, the unanchored two-pivot determinant \(a_f^2b_f^2(a_f-b_f)^3/24\) contradicts the degree-three rank-one budget, as in the [original determinant argument](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md#1-a-rank-one-projected-scalar-error-cannot-pass-two-physical-pivots).

There is therefore an actual base-live origin \(o_f\) before the second proper witness. Its head must vanish: if \((h_f)_{o_f}\ne0\), take the single genuine cubic \(P=x(x-a_f)(x-b_f)\), whose full base input is zero through the second proper witness. At \(o_f\), causality and \(JP(0)=0\) force the constant error multiplier to vanish. This would give \(JP(a_f)=JP(b_f)=0\), impossible by the exact cubic primitive pair in the [calibrated exclusion](../dirk14-width-twenty-rank-nineteen-fourth-pure-rank-rank-seventeen-exclusion/README.md#3-two-scalar-primitive-comparisons-rule-out-the-remaining-ranks). Thus the early base-live origin is genuinely head-silent.

Write \(L_7(\mathbf c)=\mathbf u+\mathbf w S(\mathbf c)\), \(\mathbf u\in U_f\). At this same retained origin, after projection,
\[
                        (\pi_f\mathbf u)_{o_f}
                            =L_7(0)(v_f)_{o_f}\ne0.
\]
The image \(\pi_f U_f=U_f/F_3\) is one-dimensional and invariant under the diagonal retained clock \(X_f\). A member is nonzero at the retained clock-zero row, so its unique eigenvalue is zero. Hence this entire quotient is supported on clock zero. This is a statement about an actual forward projection, not a formal choice of a gauge for the pure model. Since \(U_f\) itself splits by numerical clocks, every \(\mathbf u\in U_f\) has an actual decomposition into a vector in \(F_3\) and an additional vector supported just at original \(c=0\). To see this, project each clock component separately: every nonzero-clock component projects to zero and therefore belongs to \(F_3\).

## 3. The same extra line cannot account for a reflected origin at original clock one

Now work in **reversed** physical order, with \(Y=I-C\) and \(N\) the reversed transpose of the original \(A\). Causally project the true \(K=M_3\) by earliest same-clock pivots in this reversed order, writing \(\pi_r,E_r,Q_r=I-E_r\pi_r\), \(N_r=\pi_r NE_r\), and \(X_r=\pi_r YE_r\). The projected base and moving head are \(\mathbf v_r=\pi_r\mathbf b\) and \(\mathbf h_r=\pi_r B\mathbf w\), with the reversal understood. Here the retained functional is summation. The exact moments are unchanged since \(Q_r(\mathbf b\odot P(Y))\in K\) has zero coordinate sum, and the projection commutes with clock evaluation. In particular
\[
 \mathbf1^{\mathsf T}\bigl(\mathbf v_r\odot P(X_r)\bigr)
 =\mathbf1^{\mathsf T}\bigl(\mathbf b\odot P(Y)\bigr)
 =\int_0^1 P(x)\,dx
\]
through degree thirteen, using invariance of the scalar integral under reflection. This projection does not use any forward compressions of the physical tableau.

For \(\deg P\le3\) the original reflected scalar discrepancy \(N(\mathbf b\odot P(Y))-\mathbf b\odot JP(Y)\) belongs to \(M_4\). The correction \(-\pi_r NQ_r(\mathbf b\odot P(Y))\) is also projected from \(M_4\) by \(NK\subset M_4\). Thus the error lies in the constant line \(\mathbb R\mathbf h_r=\pi_r M_4\). Select the first two distinct nonzero projected weighted labels in actual reflected chronology; they again exist by the exact moments. If no weighted origin precedes the second distinct proper witness, the unanchored determinant contradicts the rank-one budget.

If an earlier weighted origin occurs, it is a retained row at **original \(c=1\)**. The genuine forward decomposition from §2 and \(BF_3\subset K\) now imply that for any \(\mathbf u\in U_f\) the vector \(\pi_r B\mathbf u\) vanishes on that original numerical fibre: the \(F_3\)-part is killed, and the other part and its same-clock projection remain supported at original \(c=0\). Apply \(\pi_r\) to the weighted original identity \(B L_7(\mathbf c)=B\mathbf u+B\mathbf w S(\mathbf c)\). Since \(L_7(1)=1\), at the reflected origin this gives \(v_{r,o}=S(1)h_{r,o}\). Any actual weighted origin therefore has \(h_{r,o}\ne0\). The anchored single cubic \(x(x-a_r)(x-b_r)\) then makes its constant error multiplier zero at that actual row, giving the same impossible two primitive values. This closes the remaining \(f_4=3\) case at nonzero coupling.

## Replay

Both exact modes pin the two original projections, recheck the cubic primitive gate, and verify that weighted multiplication and local restriction carry the forward leftover line only at the original zero clock, never the distinct reflected origin. No Lean-native whole-tableau or new overall bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
