# Eliminating the free literal second clock in linear completion

**Theorem.** In the scoped real aligned nineteen-stage two-escape ERK12 core, the literal second clock \(\theta=c_2\ne0\) can be replaced by any prescribed real \(\theta'\ne0\), preserving ordinary order twelve, the original ordinary and second-adjoint rows, all active middle clocks and the normalized heads. The pure spaces and numerical spans from grade two onward also survive. For a representative that does not introduce a second-stage numerical collision, choose \(\theta'\) outside the finite set of all other clocks. This is a gauge for the [linear completion test](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-linear-completion/README.md), not a change to the stage count or the unrestricted interval **19–20**. No claim is made about a hypothesis that explicitly prescribes an equality to the old \(c_2\). Written characteristic-zero proof with exact replay, not native Lean.

## 1. Change the two literal columns and verify the actual defects

Let \(A,\mathbf b,\mathbf c,\mathbf d,\mathbf v,\mathbf w\) be the actual tableau and head vectors of the [core theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md). In this coupled branch \(\mathbf d=-(\theta^2/2)\mathbf e_2\), \(\mathbf v=A\mathbf d\), and both \(b_2\) and \(h_2\) are zero. Define the new strict matrix by changing \(A_{21}\) to \(\theta'\), and for each \(i\ge3\) set
\[
 A'_{i2}\coloneqq (\theta/\theta')A_{i2},\qquad
 A'_{i1}\coloneqq A_{i1}+(1-\theta/\theta')A_{i2}.                 \tag{1}
\]
All other entries are unchanged. The new row sums agree except at physical2. Equivalently
\[
 A'-A=(\theta'-\theta)\mathbf e_2\mathbf e_1^{\mathsf T}
       +(\theta/\theta'-1)A\mathbf e_2
                 (\mathbf e_2-\mathbf e_1)^{\mathsf T}.            \tag{2}
\]
Now let \(C'=\operatorname{diag}(\mathbf c')\), with \(\mathbf c'=A'\mathbf1\). On all \(i\ge3\) the changed terms in \(A'\mathbf c'\) cancel because \(A'_{i2}\theta'=A_{i2}\theta\) and \(c'_1=0\). The literal second defect is \(-(\theta')^2/2\), so the new \(\mathbf d'\) is exactly that multiple of \(\mathbf e_2\). Then \(\mathbf v'=A'\mathbf d'=(\theta'/\theta)\mathbf v\). Both old heads vanish at stages 1 and 2, so (2) kills them as well as every marked head. With \(t=c_3\) unchanged, the original \(A\mathbf v=(tI-C)\mathbf v\) and \(\mathbf w=A(C-tI)\mathbf v\) give the corresponding genuine identities with \(A',C'\) and \(\mathbf w'=(\theta'/\theta)\mathbf w\). Thus the normalized middle head values, which divide by corresponding multiples of \(v_3\), are unchanged. The square and marker identities retain their degrees and shapes under this scalar rescaling.

## 2. Preserve the ordinary and reverse equations independently

Write \(Y=I-C,\ Y'=I-C'\) and \(\boldsymbol\beta^{\mathsf T}=\mathbf b^{\mathsf T}Y\). Since \(b_2=0\), \(\mathbf b^{\mathsf T}Y'=\boldsymbol\beta^{\mathsf T}\). Alignment gives \(\mathbf b^{\mathsf T}A\mathbf e_2=b_2(1-\theta)=0\). Hence (2) gives \(\mathbf b^{\mathsf T}A'=\mathbf b^{\mathsf T}A=\mathbf b^{\mathsf T}Y'\). Likewise
\[
      \boldsymbol\beta^{\mathsf T}A\mathbf e_2
                    =(h_2+\beta_2(1-\theta))/2=0 .
\]
This is the original second-adjoint sign convention \( \boldsymbol h^{\mathsf T}=2\boldsymbol\beta^{\mathsf T}A-\boldsymbol\beta^{\mathsf T}Y\). Now (2) gives \(\boldsymbol\beta^{\mathsf T}A'=\boldsymbol\beta^{\mathsf T}A\), and \(\beta_2=0\) gives \(\boldsymbol\beta^{\mathsf T}Y'=\boldsymbol\beta^{\mathsf T}Y\). Thus the actual recomputed second-adjoint row is unchanged, with its literal second entry still zero.

The \(G_g\) of the [linear completion theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-linear-completion/README.md) are unchanged. The \(\mathbf d,\mathbf v,\mathbf w\) terms change only by nonzero scalar multiples or an ineffective mark at their zero literal second coordinate. The \(\phi(\mathbf c)\) term and its marks change only on \(\mathbf e_2\), already included in every grade where they occur. This also proves that the new marker product conditions used by that theorem still hold. Ordinary moments are unchanged since \(b_2=0\), and \(G_{11}\) is the same.

For each \(j\ge1\) the scalar advance difference is
\[
      A'(\mathbf c')^{\odot j}-A\mathbf c^{\odot j}
           =\bigl(\theta(\theta')^{j-1}-\theta^j\bigr)A\mathbf e_2 .
\]
At \(j=1\) this is zero; for \(j\ge2\) it lies in \(G_{j+1}\) since \(A\mathbf e_2=\mathbf v/d_2\). The scalar target changes only on \(\mathbf e_2\), allowed for \(j+1\ge2\). The separate \(j=0\) equation is the exact row sum, already verified. For any pure input in \(G_g\), \(g\ge2\), its first read is zero and (2) changes its advance only by a multiple of \(\mathbf v\in G_{g+1}\). Pure grades zero and one are trivial. Thus all needed advance tests survive, and the linear completion theorem proves ordinary order twelve on the transformed strict tableau without restricting root arity.

## 3. State what is and is not preserved in the research chart

For grades through six the new genuine core generators and their marks already realize \(G_g\). Higher up, the terminal axis still has the genuine grade-six paired model \(F(X)=XD_5(X)\): the difference \(F(\mathbf c')-\mathbf e_{19}\) is in the same pure \(G_6\), since \(F(\mathbf c')-F(\mathbf c)\) is localized at physical2. The strict terminal column gives \(A'\mathbf e_{19}=0\); extension therefore makes \(\phi\) a genuine scalar alias on the transformed tableau. Consequently \(\phi(\mathbf c')\) and its marks realize the remaining terms of \(G_g\) at exactly the claimed grades. The linear sufficiency argument also puts every tree error in \(G_g\), so no extra pure directions occur. Hence the genuine pure spaces are identical. The numerical spans at grades \(g\ge2\) are likewise identical: scalar monomials change only on \(\mathbf e_2\in G_g\). The grade-one clock vector need not be identical.

In particular the full sixth clock spread survives, since changing \(C\) on \(G_5\) changes only an already available \(\mathbf d\)-direction. The numerical \(W=\operatorname{Ann}E_6\) is unchanged, and \(W(C'-C)=0\) since \(W\) annihilates \(\mathbf e_2\). Thus the numerical two-escape rank \(\dim(W+WC)=7\) of the [structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md) remains. The preserved positions and normalized head data are enough for using a fixed representative in the linear completion; this does not assert that equality of every historical, presentation-specific backward predicate follows merely from equality of the numerical flags. In particular the construction does not preserve a requested numerical coincidence at literal2. For an ordinary completion search one can choose \(\theta'\) outside all other clock labels; to state a subcase that requires the old equality, retain \(\theta\) or use a compatible representative. That extra subcase constraint is not needed for the order-preserving completion.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
