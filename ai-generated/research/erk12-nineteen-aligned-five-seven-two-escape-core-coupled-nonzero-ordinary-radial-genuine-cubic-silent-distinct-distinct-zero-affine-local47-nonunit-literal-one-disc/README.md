# The \((36,42)\) zero-affine disc with nonunit presentation denominators

**Theorem.** In the same paid regular real nineteen-stage zero-affine chart as the [virtual old-clock argument](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-virtual-old-clock-discs/README.md), no actual point has \(t\equiv36,\ r\equiv42\) at the same place over 47. This case differs from the previous literal-\(1\) proof: several old presentation denominators are not units at the auxiliary centre. The proof checks their exact nonvanishing separately from the integrality and residues of the essential quotients. The unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the original \(B_{10}\), first divided-square remainder, cleared matrix \(M\), and the bidegree-\((13,3)\) factor of the numerator of \(B_{10}(1)\) from the parent. The factor and \(F\) have residue Jacobian determinant 21 at \((36,42)\), so multivariable Hensel gives an exact centre \((a,b)\) in \(\mathbb Z_{47}^2\). It is not an actual tableau. The replay obtains both centre coordinates modulo \(47^8\) using the two-variable Newton updates.

## 1. Prove the actual quotient reductions at the centre

For a polynomial value observed nonzero modulo \(47^8\), its valuation and first nonzero digit are exact, because the true value has the same truncation. For every rational coefficient used to identify the tenth label, the replay computes these data for numerator and denominator separately. Subtracting the valuations and dividing their first unit digits proves the valuation and reduction of the **quotient**, even if the denominator itself is not a unit.

The three \(B_{10}\) coefficients are integral and reduce, in increasing degree, to \(43,24,27\). The recovered tenth label from the first remainder is integral and reduces to \(1\). The leading coefficient of \(B_{10}\) and its derivative at the root \(1\) are units, with residues \(27\) and \(31\). The first square's norm denominator has valuation 2, both remainder denominators have valuation 1 and the slope numerator is a unit. Thus the exact norm identity and \(F(a,b)=0\) imply that this recovered label is a root of \(B_{10}\). The chosen transverse factor also gives \(B_{10}(1)=0\) exactly, since its specialized denominator is nonzero. The two roots are in the same simple residue disc, so uniqueness makes the recovered label literally \(1\).

## 2. Specialize the cleared determinant without inverting any head pivot

For this step nonzero denominators are enough; the rational expressions need not reduce individually. The 87 old coefficient denominators have primitive valuation 0 or 1, and the nine symbolic \(D_g,H_g\) coefficient denominators have valuation 1. The common clearing denominator \(d\) has primitive valuation 2; the removed common factor of the matrix and the homogeneous recovery numerator \(J_1\) are units in their primitive integer representations. Each of these statements certifies nonvanishing at the exact centre, and none replaces the quotient calculation in §1.

The exact literal-\(1\) tap identities in the parent say the fourth donor column vanishes in the cleared determinant, using \(H_g=fD_g\) at that label rather than division by \(D_g\) or \(C_+\). With the just-paid denominators these identities specialize exactly, so \(M(a,b)=0\). For the common integral matrix the transverse derivative \(F_r\) reduces to 26, and the four tangent maximal minors reduce to \(26,6,46,17\). The parent's divided-difference argument gives rank three away from the exact centre and rank zero at it. Neither rank is the true paid rank two, excluding the entire disc in a common valued algebraic closure.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
