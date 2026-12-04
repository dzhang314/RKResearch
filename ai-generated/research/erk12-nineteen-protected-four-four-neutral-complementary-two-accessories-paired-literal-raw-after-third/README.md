# The single retained raw precedes the third positive stage in the literal paired chart

**Theorem.** Under the original real 19-stage, order-twelve, strictly explicit [literal paired 4/5 and 6/7 hypotheses](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-tail/README.md), suppose that the first positive honest stage in the strict comparison is 12, and write \(I\) for the single raw among 13–17. This raw must precede the third positive stage. Thus it can only occupy physical 13 or 14. This test does not assume its relay weight is zero, and it does not assign any value to its clock.

Use the [five-score interpolation and signed-weight facts](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-five-score-pencils/README.md). In particular all five honest signed weights and the raw signed weight are nonzero, the raw reflected clock \(z\) is distinct from the positive fixed reflected clocks \(s_i=1-x_i\) (in stage order), and the original trace corrections at grades seven and eight are \(G\mathcal P_0\) and \(G\mathcal P_1\), with \(G=JF\) for the six-node forward polynomial \(F\). The comparison is not assumed to have full order.

## Use one raw coordinate to pay one polynomial moment

Set \(T_i\coloneqq S_i(s_i-z)\) at the five honest sites, where \(S\) is the signed row, and normalize their numerical inputs and advances by \(T_i\). For any input on those sites, choose its raw value so that its total signed read, including the raw, is zero. Other retained coordinates are zero. Because
\[
 p(s)=p(z)+(s-z)q(s),                                           \tag{1}
\]
the completed vector belongs to grade six if its normalized honest inputs annihilate \(\mathcal P_2\), and to grade seven if they annihilate \(\mathcal P_1\). This uses the actual folded annihilators \(S\mathcal P_3,S\mathcal P_2\). The honest scalar model is the degree-at-most-six interpolant of the unnormalized honest inputs; no numerical raw value enters that interpolation.

Write \(d_i(N)\) for the reciprocal product of the differences \(s_i-s_j\) for \(j\in N\setminus\{i\}\), zero outside \(N\). Take grade-six input \(Z_i=d_i(\{2,3,4,5\})\). If \(I\) follows the third honest positive, the advance vanishes at the first two positive nodes. Its three signed moments at grade seven vanish. Combining these moments with the polynomials \((s-z)\) and \(s(s-z)\) removes its unknown raw advance and shows that the normalized honest advances on 3,4,5 have their first two moments zero. Earlier raw advances vanish by strictness and the terminal signed weight is zero. Therefore the five normalized honest advances equal \(\rho u_i\), where \(u_i=d_i(\{3,4,5\})\) and \(\rho\) is one scalar.

Let \(g_i=\beta_i/T_i\ne0\), with \(\beta_i\) the ordinary Lobatto weights and \(l_j\) the full seven-node cardinal at \(x_j\). Calibrating the true grade-six primitive at \(x_1\) gives
\[
 \sum_{j=2}^{5} \frac{\beta_i Z_jg_j}{\beta_j}
 \left[Jl_j(x_i)-G(x_i)Jl_j(x_1)/G(x_1)\right]
   =\rho u_i g_i,\qquad  i=2,3,4,5.                              \tag{2}
\]

Now take the second completed selector, of grade seven, with normalized honest inputs \(W_j=d_j(\{3,4,5\})\). **Its actual advance vanishes at the first three honest positives**, because its only other input, at the raw, follows all three. The first two zeros determine the affine correction multiplying \(G\); the third gives the extra fixed row
\[
 0=\sum_{j=2}^5 \frac{\beta_3 W_j g_j}{\beta_j}
 \left[Jl_j(x_3)-G(x_3)
 \left(\frac{Jl_j(x_1)(x_3-x_2)}{G(x_1)(x_1-x_2)}
       +\frac{Jl_j(x_2)(x_3-x_1)}{G(x_2)(x_2-x_1)}\right)\right]. \tag{3}
\]
Together (2)–(3) form a \(5\times4\) matrix in the four nonzero \(g_j\). Its five maximal minors, computed over the exact degree-eight fixed clock field, have degrees 2,2,2,2,3 and unit gcd at all fifteen orientations. Thus no scalar \(\rho\) is possible. The argument eliminates the raw clock through original moments instead of dividing by the raw relay or by a physical tap.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED_SIBLING.sha256
    set -o pipefail
    python -B certificate.py | diff -u certificate.expected.txt -

Python 3 and python-flint 0.9.0; the fifteen cases represent all 120 assignments. This is a scoped written proof with exact replay; the two earlier raw placements and unrestricted width 19 remain open.
