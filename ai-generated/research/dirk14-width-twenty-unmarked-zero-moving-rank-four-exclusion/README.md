# The complete rank-four reverse core is impossible at zero moving coupling

**Exclusion.** In an original real ordinary lower triangular order-fourteen tableau of width twenty, assume \((e_6,e_7,e_{11})=(13,14,20)\), the genuine three nonzero-defect masks, \(f_4=4\), and zero ordinary moving coupling. The genuine invariant reverse core \(U=U_r\subset M_6\) cannot have dimension four. This includes arbitrary numerical poles, raw signed/zero ordinary weights, and zero diagonals. No rank below four, zero-moving chart as a whole, or general width-twenty exclusion is asserted.

Write \(Y=I-C\), \(N\) for \(A^{\mathsf T}\) in actual reflected chronology, \(M_j=\operatorname{Ann}E_{13-j}\), \(D_j=N(Y^{j-1}b)-Y^j b/j\), and \(\alpha=bw\) for a true grade-four head \(w\). The [actual full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) gives \(D_1=D_2=0\) and the original zero first row of \(N\), at the real terminal \(s\) with \(Y_s=0\) and \(b_s\ne0\) by the narrower-width result. The exterior relation \(L_7(c)=w S(c)\) gives \(w_s\ne0\) at \(c_s=1\), so \(\alpha_s\ne0\). The actual order pairing gives \(\alpha\in M_4\); zero moving coupling gives \(\alpha\in U\). There is no terminal peeling or replacement of ordinary weights in the proof.

## 1. A literal two-receiver obstruction, even for signed weights and either clock sign

The following argument is used at several actual invariant spaces. Project an actual \(Y\)-invariant subspace \(K\) that kills summation by causal within-clock pivot elimination, deleting its earliest pivots in each fibre. Let \(\pi,E,Q=I-E\pi\) denote projection, zero reinsertion and the correction into \(K\), and put \(B=\pi NE,\ X=\pi Y E,\ v=\pi b\). Clocks commute with \(\pi,Q\); \(B\) is lower triangular because the elimination only changes later same-clock coordinates. The retained summation of \(v X^j\) remains the original exact scalar moment. In particular there are at least two distinct nonzero \(v\)-weighted numerical clocks: otherwise the nonnegative polynomial \(x\prod(x-z)^2\), over the at-most-one nonzero live label, has zero quadrature but strictly positive integral.

Let \(u,v_1\) be the **first two distinct proper weighted clocks in the retained physical reflected order**. The witness for each is a literal retained row with nonzero scalar weight; their clocks are nonzero and distinct, not assumed positive. The two scalar probes
\[
                   P=x(x-u)(x-v_1),\qquad xP
\]
vanish at every weighted row through the second witness (including any earlier origin), and numerical output vanishes at both witnesses by true triangularity. Their primitive evaluations at those two clocks have determinant
\[
 \det
 \begin{pmatrix}
 JP(u)&J[xP](u)\\ JP(v_1)&J[xP](v_1)
 \end{pmatrix}
                 =\frac{u^3 v_1^3(u-v_1)^3}{120}\ne0 .
\]
The nonzero actual scalar weights at the witnesses preserve that rank. Thus the full projected real scalar primitive errors through degree four cannot all lie in one fixed line or in zero. The literal correction from the original \(N\) is \(-\pi NQ\).

In particular if \(M_4\) is invariant and \(\dim M_5-\dim M_4\le1\), take \(K=M_4\). The true degree-through-four errors and \(NQ\) are in \(M_5\), whose quotient image would have dimension at most one, contrary to the detector. Also \(M_5\ne M_6\): equality makes \(M_5\) invariant under both advances, and its projection would make all the same errors exactly zero. This proves \(\dim M_5\le5\) here from \(\dim M_6=6\) without assuming a rank gain that may be absent in an unrelated case.

## 2. Rank-four bands and the exhaustive rank exits

Suppose \(k=\dim U=4\). The [true single-exit adjoint bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) give
\[
                  M_6=U+\eta\mathcal P_1(Y),\qquad
                  M_7=U+\eta\mathcal P_2(Y).
\]
Here there are at least four effective numerical head labels modulo \(U\). The genuine \(Y\) advances give \(M_5\subset U+\mathbb R\eta\): a nonzero linear moving term at \(M_5\) would give a quadratic term at \(M_6\), impossible on those effective labels. Applying the same advance from \(M_4\) then gives \(M_4\subset U\).

The actual \(D_3\), terminal-zero and nonzero at the first weighted proper event, has a second independent terminal-zero direction in \(M_4\), either \(YD_3\) when its numerical support uses more than one clock, or \(ND_3\) otherwise. In the one-clock case the [original two-event calculation](../dirk14-width-twenty-unmarked-three-masks-rank-two-two-reflected-repeats/README.md#1-a-first-and-second-proper-weighted-event-in-the-original-reflected-data) shows \(ND_3\ne0\) at the second weighted proper pivot, where the supported \(D_3\) itself is zero. Distinct proper events exist by the same scalar-moment test. Since \(\alpha\in M_4\) but \(\alpha_s\ne0\), it is independent of those two terminal-zero rows. Therefore \(\dim M_4\ge3\).

If \(\dim M_4=4\), it equals the invariant \(U\), with a following \(M_5\) gain at most one by §1, impossible. Thus \(\dim M_4=3\); the same §1 gives strict growth to \(M_5\) if equality would make \(M_4=M_5\) invariant, so \(\dim M_5=4\) or \(5\).

* If \(\dim M_5=4\) and its moving quotient is nonzero, \(M_5\cap U=M_4\). The actual advance \(Y M_4\subset M_5\cap U=M_4\) makes it invariant with unit gain, impossible by §1.
* If \(\dim M_5=4\) and its moving quotient is zero, \(M_5=U\). Since \(NM_4\subset M_5=U\), the image of \(NU\) modulo \(U\) has dimension at most one (its kernel contains the genuine three-dimensional \(M_4\) inside the four-dimensional \(U\)). On projecting \(K=U\), all genuine scalar degree-through-four errors are in \(M_5=U\); the corrections lie in that one fixed image of \(NU\). This is again the exact two-receiver contradiction of §1.
* If \(\dim M_5=5\), then \(M_5=U+\mathbb R\eta\). Project \(K=U\), put \(h=\pi\eta\), and consider the scalar/marked inputs \(vP-hq\) for \(m=5,6\), \(\deg P\le m,\ \deg q\le m-5\). The genuine marked row \(\eta q(Y)\) is in \(M_m\) since \(\eta\in M_5\), and its original \(N\) image is in \(M_{m+1}\). The true scalar primitive error lies in \(M_{m+1}\) too, and the projection correction \(NU\subset M_6\) since now \(U\subset M_5\). Hence the proper full error is in \(h\mathcal P_{m-4}(X)\) in **both** actual grades. The scalar commutator through degree five is originally in \(M_7\), with exact correction in \(\pi(NU+YNU+N^2U)\subset\pi M_7=h\mathcal P_2(X)\) from the same true \(U\subset M_5\). The retained summation has the original scalar moments. These are precisely the paid hypotheses of the [weighted refunded fifth-debut obstruction](../dirk14-weighted-fifth-debut-invariant-core/README.md), including its allowance of head-only, signed, or repeated-clock rows. No lower-grade marked hypothesis and no physical order preservation of the projected matrix is claimed. It gives the contradiction in this final rank case.

Thus all actual \(k=4\) arrangements of these original hypotheses are excluded.

## Replay

The two exact modes check the determinant for two genuinely distinct nonzero clocks (including opposite signs), the rank cases and the actual grade budgets on each projected error. The referenced parent proofs supply the true rooted identities and one-exit polynomial bands. No Lean run or narrower physical tableau is used.
