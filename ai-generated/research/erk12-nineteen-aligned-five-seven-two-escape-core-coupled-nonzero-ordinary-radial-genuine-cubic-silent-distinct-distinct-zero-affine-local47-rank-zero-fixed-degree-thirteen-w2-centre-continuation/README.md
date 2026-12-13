# A separate two-digit centre obstruction on the fixed degree-thirteen fibre

**Held source only.** At the single pair \((\alpha,r_\alpha)\) of the [ingress pilot](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-fixed-degree-thirteen-transverse-pilot/README.md), assume canonical \(F=M=0\) in residue, the paid affine/filled guards, and a unit transverse Jacobian for the **selected** rows \(P,Q\) from \(F,B_1,\ldots,B_4\). Here \(A=M_{1,1}\) and \(B_j=M_{j,0}\) are the original common integer entries, and the pair contains at least one \(B_j\). This lemma gives one independent obstruction: **a single nonzero first digit of any \(B_j\) at the auxiliary two-row centre excludes both new double poles in this scoped disc**. A first zero digit of \(A\) is never treated as exact vanishing. No change to the separately sealed ingress driver, no additional computation, and no unrestricted real ERK12 improvement.

## 1. The unramified comparison field versus an arbitrary actual place

Choose the literal monic lift \(\widetilde h\) of the pinned irreducible degree-thirteen residue polynomial with coefficients in \([0,46]\). In a common valued extension choose the Hensel root \(\xi\) of \(\widetilde h\) lifting the specified \(\alpha\). The derivative is a unit by separability. Let \(K_0=\mathbb Q_{47}(\xi)\) and \(\mathcal O_0=\mathbb Z_{47}[\xi]\). This is the unramified subfield needed for the **auxiliary** centre, not a restriction on the possible actual tableau's place. To see the integer valuation directly, write a nonzero element of \(K_0\) in \(1,\xi,\ldots,\xi^{12}\), divide its rational local coefficients by their minimum power of \(47\), and reduce. The resulting nonzero polynomial of degree below 13 cannot vanish at \(\alpha\). Thus its valuation equals that minimum integer, and \(\mathcal O_0\) is exactly the valuation ring. The basis exists because the monic lift is irreducible over \(\mathbb Q_{47}\) by irreducible reduction. The actual place can have ramified, noninteger depths throughout.

Use the approximate pair \(c^*=(\xi,\widetilde r(\xi))\), where \(\widetilde r\) uses the pinned coordinate coefficients lifted to \([0,46]\). Both \(P(c^*)\) and \(Q(c^*)\) lie in \(47\mathcal O_0\). By the unit residue Jacobian \(\bar J\) (rows \(P,Q\), columns \(t,r\)), multivariable Hensel gives one exact auxiliary centre \(c_0=(t_0,r_0)\) in \(\mathcal O_0^2\) lifting this pair and solving \(P=Q=0\). This is the same unique centre in any extending valued disc, by the unit two-coordinate divided-difference matrix. No requirement \(P=Q=0\) is added at a true both-poles point.

## 2. The entire conditional computation is one \(W_2\) correction

Let \(k=\mathbb F_{47}[T]/h\), and use the concrete finite ring
\[
                    W_2=(\mathbb Z/47^2)[T]/\widetilde h .
\]
Evaluate the **original primitive integer** \(F,A,B_j\), with the same common normalization before reducing their coefficients. Reductions already stored just modulo \(47\) do not determine this calculation. In \(W_2\) take \(t^*=T\), \(r^*=\widetilde r(T)\); its basis is monic, so the coordinates of each zero-residue value are all multiples of 47. Divide the basis representatives in \(\{0,\ldots,47^2-1\}\) coefficientwise by 47 and reduce in \(k\). This defines the unambiguous first digit of a zero-residue element of \(W_2\), not an inverse of 47 in that ring.

In the residue field solve just
\[
        \begin{pmatrix}d_t\\d_r\end{pmatrix}
          =-\bar J^{-1}
             \begin{pmatrix}\overline{P(c^*)/47}\\
                             \overline{Q(c^*)/47}\end{pmatrix}.
\]
Any lifts of \(d_t,d_r\) give \(c^{(1)}=c^*+47(d_t,d_r)\) modulo \(47^2\). A direct multiply-back checks that \(P,Q\) both vanish there modulo \(47^2\). The polynomial Taylor remainder is divisible by \(47^2\), and the unit divided-difference matrix between this point and the exact \(c_0\) shows \(c_0=c^{(1)}\) modulo \(47^2\). For a canonical \(S\) among \(A,B_1,\ldots,B_4\), the actual centre digit is consequently
\[
        s_1=\overline{S(c_0)/47}
            =\overline{S(c^*)/47}+\bar S_t d_t+\bar S_r d_r .
\]
The derivatives are evaluated at the same pinned residue. Direct evaluation at \(c^{(1)}\) provides an optional independent check of these five identities in \(W_2\); no alternate field, row pair, or second Newton iteration is needed. The two chosen rows have zero digit by construction. The only inversion in this step is the already paid \(2\times2\) determinant in **\(k\)**.

## 3. Interpretation and strict limits

Suppose a true both-poles solution lies in this disc. By the [transverse lemma](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-rank-zero-simple-fibre-transverse-ingress/README.md) the difference from \(c_0\) has minimum depth \(v(A(t,r))+d e\), with \(e>0\) and \(d\ge1\) the smallest index among the chosen \(B\) rows. The [canonical ladder](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-canonical-five-entry-valuation-ladder/README.md) gives \(v(B_j(t,r))=v(A(t,r))+je\) for every \(j\). Thus
\[
          A(c_0)\ne0,\quad v(A(c_0))=v(A(t,r))\ge1,\quad
          v(B_j(c_0))>v(A(c_0)) \quad(1\le j\le4).
\]
The inequality \(v(A(c_0))\ge1\) uses its zero residue **and its membership in the unramified \(K_0\)**, not integrality of valuation at the actual point a priori. Each strict inequality for \(B_j(c_0)\) follows since both its actual value and its divided-difference correction are deeper than the amplitude. Consequently a nonzero \(b_{j,1}\) contradicts the true branch, also over every conjugate and every ramified extending place. It would be an exclusion at this one chosen residue pair, not all fibres of the factor.

If \(a_1\ne0\), it certifies the exact nonzero \(A(c_0)\) and \(v(A(c_0))=1\), not an exclusion alone. If \(a_1=0\), then only \(A(c_0)\in47^2\mathcal O_0\) is proved; exact vanishing is still open. If all \(B_j\) first digits are zero, there is **no exclusion from this test**. A further bounded check would need a new paid obstruction, not the assumption that success of the first Hensel calculation supplied an exact centre identity. As a conditional consequence independent of these digits, when \(d>1\) an actual both-poles point would have \(v(B_1(c_0))=v(A(c_0))+e\) (the correction is strictly deeper), so \(e\) itself would be a positive integer even in a ramified extension. No such comparison is claimed at \(d=1\).

This packet is a source-only continuation conditional on a successful ingress receipt and its selected row pair. No arithmetic result has been added to either packet.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
