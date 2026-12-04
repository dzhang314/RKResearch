# Three actual Gaussian witnesses close the remaining rank-three adjoint case

**Theorem (real, scoped).** Consider the original ordinary real lower triangular 20-stage order-fourteen window \((e_6,e_7,e_{11})=(13,14,19)\) with \(\dim U_r=3\), where \(U_r\) is the invariant reverse core in \(M_6\). If the ordinary weighted moving coupling is zero, the actual fourth adjoint \(M_4\) cannot have rank three. In combination with the [rank-sixteen exclusion](../dirk14-width-twenty-rank-nineteen-general-rank-sixteen-exclusion/README.md) and the [nonzero-coupling rank-seventeen exclusion](../dirk14-width-twenty-rank-nineteen-nonzero-coupling-rank-seventeen-exclusion/README.md), this rules out the entire three-dimensional invariant reverse core in this rank window. It does not rule out one- or two-dimensional cores or improve the unrestricted real stage interval 20–21.

As usual, grade is rooted tree size minus one, \(M_j=\operatorname{Ann}E_{13-j}\), \(Y=I-C\) in reflected physical order, and \(N\) the reversed transpose of \(A\). The original reflected ordinary weights are \(\mathbf b\).

## 1. Project only the true third adjoint and locate its last invariant line

The [third-rank theorem](../dirk14-width-twenty-rank-nineteen-local-terminal-singleton-split/README.md#1-the-genuine-third-adjoint-rank) gives \(\dim M_3=2\) with \(M_3\subset U_r\). At \(\dim M_4=3\), its noninvariance by the [previous invariant-fourth exclusion](../dirk14-width-twenty-rank-nineteen-invariant-fourth-exclusion/README.md) gives \(K=M_4\cap U_r=M_3\). Then \(YK\subset M_4\cap U_r=K\) by genuine clock advancement. Choose a true \(\boldsymbol\eta_*\in M_4\setminus K\) lifting the nonzero constant moving direction in \(M_4/U_r\). The ordinary band degree cap also gives
\[
                                M_5\subset U_r+\boldsymbol\eta_*\mathcal P_1(Y).
\]
This containment follows by comparing actual clock powers in \(M_6/U_r\); the true representative \(\boldsymbol\eta_*\) differs from a nonzero constant times the band head by a member of \(U_r\), which is invariant.

Causally project \(K\) by earliest same-clock pivots: \(\pi\) is reduction, \(E\) zero reinsertion, \(Q=I-E\pi\) onto \(K\), \(X\pi=\pi Y\), \(N'=\pi NE\) is lower triangular, \(\mathbf v=\pi\mathbf b\), and \(\mathbf h=\pi\boldsymbol\eta_*\). The projection preserves sums on each numerical fibre because its fibre changes are in \(K\). Thus summation of \(\mathbf v\odot P(X)\) retains all exact scalar moments through degree thirteen.

The [ordinary zero-coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md#2-weighted-multiplication-is-either-pure-core-or-injective-on-the-head) only needs the original \((e_6,e_7)=(13,14)\) and zero coupling, not an adjoint fourth rank or a terminal crossing. It puts \(B F_7\subset U_r\), where \(B\) is ordinary weight multiplication. Thus, taking the ordinary weights times \(L_7(\mathbf c)\in F_7\), every non-Gaussian raw weight block belongs to its local \(U_r\), and its ordinary pool is zero. Scalar moments identify the seven remaining pooled weights as the fixed seven-node Gaussian rule; the weights at all seven proper Gaussian clocks are nonzero. Reflection \(x\mapsto1-x\) leaves this label set unchanged. We use both the raw block statement and the positive or nonzero numerical pools, not a sign hypothesis on any physical stage.

For \(\deg P\le3\) the original reflected primitive error belongs to \(M_4\), and the projection correction \(-\pi NQ(\mathbf b\odot P(Y))\) is also projected from \(M_4\) because \(NK=NM_3\subset M_4\). Hence the projected primitive error lies in the constant line \(\mathbb R\mathbf h\). If no retained weighted origin preceded the second distinct proper weighted witness, the [unanchored two-pivot determinant](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md#1-a-rank-one-projected-scalar-error-cannot-pass-two-physical-pivots) on two cubics would already contradict that rank-one error. There are at least two nonzero proper weighted labels by the retained exact moments. A genuinely weighted early origin therefore exists. Its raw block belonged to \(U_r\) by zero coupling, so the actual one-dimensional invariant image \(\pi U_r\) is nonzero at clock zero. It is consequently supported **only** there. Write \(\mathbb R\mathbf r=\pi U_r\). At every other non-Gaussian clock the projected raw weight block has been killed. At each Gaussian node the projection preserved the nonzero ordinary pool. Thus the retained **proper weighted labels are exactly the seven actual Gaussian labels**, with arbitrary residual individual signs or repetitions at a label.

## 2. Pay the affine budget and refund the third proper diagonal

For a scalar polynomial \(P\) put \(JP(x)=\int_0^x P(t)\,dt\), and let
\[
    R(P)=N(\mathbf b\odot P(Y))-\mathbf b\odot JP(Y)
\]
be its original primitive error. For \(\deg P\le4\), \(R(P)\in M_5\) and the projection correction is in \(\pi NK\subset\pi M_4\). Thus the projected primitive error is in \(\mathbf h\mathcal P_1(X)+\mathbb R\mathbf r\). Let \(K_N=YN-NY-N^2\). On original scalar input of degree at most three its exact defect is \(YR(P)-R(xP)-R(JP)-NR(P)\in M_5\). The actual difference \(K_{N'}\pi z-\pi K_N z\) on an arbitrary original input \(z\) is
\[
       \pi NQYz-X\pi NQz+\pi N^2Qz+\pi NQNz-\pi NQNQz .
\]
It lies in \(\pi(NK+YNK+N^2K)\subset\pi M_5\). Hence the projected commutator through degree three has the same affine head plus origin-local line budget. At any proper (nonzero) clock the extra line \(\mathbf r\) is zero.

Let \(a,b,c\) be the first three distinct nonzero **weighted** labels in retained reflected chronology. Each witness is the first retained row of its label with \(v_i\ne0\). Earlier head-only or repeated rows do not alter the witness rule. At the first witness, the strict prefix of \(\mathbf v X\) is zero. If this witness has zero head, the commutator and the absence of the extra origin-local term there force that projected diagonal zero; the primitive of \(x\) then has zero numerical output there but nonzero \(JP(a)\), impossible with zero head. At the second witness, use \(x(x-a)\) for the same diagonal refund if its head is zero. Then \(x(x-a)^2\) (degree three) has zero numerical output there but positive primitive at \(b>0\), also impossible. Thus both first heads are nonzero.

Take the scalar probe \(P_3=x(x-a)(x-b)\). Its actual weighted input is zero through the first two proper witnesses and on the entire strict third prefix, including all weighted origin rows. The commutator output is zero at the first two witnesses, which have nonzero heads, so its affine head multiplier in the degree-three budget has two distinct proper roots and is identically zero. The origin-local line vanishes at the third witness. There the commutator equals minus its diagonal squared times the nonzero pivot input \(v_iP_3(c)\), so that diagonal is zero. All these refunds use the original causal quotient, not a putative quadrature tableau.

## 3. Two exact anchored primitives contradict the fixed Gaussian clocks

Use \(P_3\) as above and \(P_4=x^2(x-a)(x-b)\). Both weighted inputs vanish strictly before the actual third proper witness and have zero output there because it is explicit. Their projected primitive errors at the first three proper witnesses now give
\[
             JP_3(z_i)=(h_i/v_i)\,\gamma,\qquad
             JP_4(z_i)=(h_i/v_i)\,R_*(z_i),\qquad z_i=a,b,c,
\]
where \(\gamma\) is constant from degree three and \(R_*\) is affine from degree four; absorb the common sign into those multipliers. The latter formula has no additional local term at these nonzero clocks. At the smaller numerical value of \(a,b\), \(JP_3\) is strictly positive, so \(\gamma\ne0\). This comparison of numerical values does not reorder physical witnesses. Eliminating the head-to-weight ratios gives the necessary vanishing of the determinant with rows
\[
                          \bigl(JP_3(z_i),\ z_i JP_3(z_i),\ JP_4(z_i)\bigr)
                          \quad (z_i=a,b,c).
\]
No division by an individual primitive value or head entry is used in this elimination.

This determinant is nonzero for each fixed Gauss choice. Both exact split places \(643,673\) have seven distinct roots of the reflected shifted Legendre polynomial, and in each residue field all 105 unordered-first-pair/distinguished-third choices have a nonzero determinant. The primitive denominators up to five and the leading coefficient of the shifted Legendre polynomial are units in both places. For the characteristic-zero implication, its seven roots are integral over \(\mathbb Z_{(p)}\) after normalization to monic; reduce their full factorization at a maximal ideal of the ring they generate over \(\mathbb Z_{(p)}\) lying over \((p)\). They reduce bijectively to the seven distinct residue roots, so an exact real zero determinant would yield a zero in the verified list. The two modes use independent modular determinant computations and different split primes. This is the contradiction.

## Replay

The two exact modes pin the original clock-band results and verify all 105 roles per place, including the split-root, multiplicity, and denominator guards. The chronological origin cut and third-pivot refund are supplied by the preceding mathematical proof. This is not an end-to-end Lean-native theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
