# Reconstruct the ordinary and second-adjoint weights from the physical hull

**Theorem.** In the regular silent-literal-origin genuinely coupled radial ERK12 chart, fix the candidate middle clocks, normalized grade-eight relation, and the allocation of the genuine heads at the double fibres. The ordinary pooled weights are fixed by the forward relation and its degree-sixteen hull. The individual signed weights and the actual second-adjoint row are then fixed by two residues per double fibre and the true literal terminal read. The formulas are necessary for actual tableaux; they neither assert that a candidate is realizable nor give a global finite enumeration or an unrestricted bound improvement. The real ERK12 interval remains **19–20**. Written characteristic-zero proof with an exact replay, not native Lean.

## 1. Determine the endpoint normalizations and two head transforms

Use normalized \(X_i=c_i/t\) and the middle head \(V_i\). The literal terminal weight is \(1/42\) by the [two-escape structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md). The literal origin is \(\boldsymbol h\)-silent; also its head \(W_1\) is zero. Hence every row of \(L_5=\boldsymbol h^{\mathsf T}P_3(C)+\mathbb R(\boldsymbol b^{\mathsf T}\operatorname{diag}\boldsymbol W)\) vanishes there, and \(\mathbf e_1\in E_6\). The scalar model \(M\) of that axis has \(M(0)=1\) by its literal first read and \(M(1)=0\) by the terminal-zero property of \(F_6\). Since \(C\mathbf e_1=0\), \(XM\) is a genuine grade-seven alias. The [exact aliases](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade) are \((1-X)XD_5(X)\) and \(\phi(X)\), where \(\phi(1)=1/42\). Thus the terminal value kills the \(\phi\)-coefficient, and \(D_5(0)=-1\) gives \(M=-(1-X)D_5(X)\) in the actual unnormalized variable. Its integral is \(1/42\), proving \(b_1=1/42\) without assuming the numerical origin is a singleton. Literal2 has \(b_2=h_2=0\).

Use \(a_8V+c_8=0\) for the genuine relation normalized by the coefficient of \(\Theta\) as in the [zero-affine theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-prefix-gate/README.md#1-normalize-the-true-grade-eight-relation-without-assuming-an-early-pivot). Let \(T\) be the actual monic sixteen-site hull from the [late-double theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-reverse-late-double/README.md#2-determine-the-affine-filter-and-the-entire-tail-hull). In these coordinates write
\[
 {\cal H}_j(X)\coloneqq\sum_{i=3}^{18}\frac{h_i V_i^j}{X-X_i},
   \qquad
 \lambda_T T\coloneqq a_8^2qP-\mathcal S a_8c_8-c_8^2 ,
 \qquad \lambda_T\ne0 .                                             \tag{1}
\]
Here the actual square is \(V^2=\mathcal S V+qP\). All these are ordinary rational Cauchy transforms with simple poles at numerical labels, even when \(T\) has double factors. The true pure relation and square give \(a_8{\cal H}_1+c_8{\cal H}_0=0\) and \({\cal H}_2=\mathcal S{\cal H}_1+qP{\cal H}_0\), by matching residues and using the genuine moment decays at infinity. The true nonzero Hankel determinant is \(\delta/T\). Consequently
\[
     a_8^2\delta/T=\lambda_T T\,{\cal H}_0^2 .
\]
Since \(a_8,\delta,\lambda_T\ne0\), over the real field the rational function \(T{\cal H}_0/a_8\) is a nonzero constant \(k\). This determines the forms
\[
                       {\cal H}_0=k a_8/T,\qquad
                       {\cal H}_1=-k c_8/T .                       \tag{2}
\]

## 2. Get the absolute ordinary scale from a fixed midpoint residue

Let \({\cal B}_{\rm mid}\) be the Cauchy transform of the true middle \(b_i\), and let \({\cal B}_*\) be the transform of the five fixed interior Lobatto weights at the corresponding normalized nodes. The reference rule is the exact seven-node rule through scalar degree eleven from the [fixed-node calculation](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md); its endpoint weights are \(1/42\), and have been removed in both transforms. Thus the two transforms agree through their first twelve moments, so \({\cal B}_{\rm mid}-{\cal B}_*=O(X^{-13})\).

Use the true normalized coupling \(\eta b_iP_i=h_i(V_i-\mathcal S_i)\), obtained from the original head-marker and adjoint relations as in the [literal reverse theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-reverse-pair/README.md#2-recover-the-first-three-reverse-ratios-and-the-matched-head). Multiplying the scalar quadrature difference by \(P\) and comparing residues gives
\[
             P({\cal B}_{\rm mid}-{\cal B}_*)
                      =({\cal H}_1-\mathcal S{\cal H}_0)/\eta .
\]
Both expressions decay at infinity, and \(P\) vanishes at every fixed interior node even if that node is also a genuine middle clock. Thus the equality does not divide by \(P_i\) or \(V_i\) at an actual stage.

Likewise \(c_8{\cal B}_{\rm mid}+a_8 q{\cal H}_0/\eta\) has zero residues at every actual middle clock, since \(b_iV_i=h_iq_i/\eta\) and \(a_8V_i+c_8=0\). Substituting the last equality and (1)–(2) makes this pole-free function equal to
\[
                   c_8{\cal B}_*+(k/\eta)\lambda_T/P .
\]
At the fixed midpoint \(X=1/(2t)\), \(c_8=\Theta\), irrespective of whether a genuine stage occupies the midpoint. The residue there must be zero. The fixed weight is \(\omega_*=128/525\), and in the unnormalized variable \(D_5'(1/2)=5/4\), \(\phi(1/2)=-5/1344\). Thus
\[
 \omega_*P'(1/(2t))\Theta(1/(2t))
      =-\frac{4}{3D_5(2t)}\,\omega_*D_5'(1/2)(1/2-1)\phi(1/2)
      =-\frac{1}{1323D_5(2t)} .
\]
Here the scaling factors \(t\) and \(1/t\) cancel in \(P'\Theta\). It follows that
\[
         \frac{k}{\eta}=\frac{1}{1323D_5(2t)\lambda_T},\qquad
         {\cal B}_{\rm mid}={\cal B}_*-
                  \frac{\mathcal S a_8+c_8}{1323D_5(2t)\lambda_T\,P T}.       \tag{3}
\]
In particular the absolute ordinary pooled residues are already fixed by the forward numerical relation. The midpoint argument compares a pole-free identity, not the value of a potentially singular stage weight at that node.

## 3. Recover the actual individual signed weights

At a singleton, the residue of \(a_8/T\) is \(h_i/k\). At a double, the residues of \(a_8/T,-c_8/T\) supply the sum of the two \(h_i/k\)'s and the sum weighted by their two distinct heads. The two-by-two Vandermonde system is invertible even when the pooled \(h\) is zero. Thus, once the heads are assigned to physical positions, the normalized individual signed weights are determined. If \(P_i\ne0\), assign \(b_i=(k/\eta)(h_i/k)(V_i-\mathcal S_i)/P_i\). If \(P_i=0\), the normalized relation \(a_8V_i+c_8=0\), with \(c_8=\Theta\ne0\) at fixed roots, ensures \(V_i\ne0\), and assign \(b_i=(k/\eta)(h_i/k)q_i/V_i\). A zero head away from the fixed nodes uses the first formula with no zero-head division. Thus (3) describes the pools and these formulas describe the individual ordinary weights, which need not be positive or equal on a fibre.

Finally the actual stage-18 formulas determine nonzero \(\eta\) from its clock and head, using the appropriate nonzero member of \(V_{18},P(X_{18})\). Together with (3) this gives \(k\) and all individual \(h_i\) in their original normalization. These reconstructed weights are inputs for the separate linear completion test; the rational identities do not supply a tableau or remove the need to test it.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
