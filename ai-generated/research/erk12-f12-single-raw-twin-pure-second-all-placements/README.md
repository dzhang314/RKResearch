# A pure balanced offsite twin: every physical placement

This extends the [adjacent-twin moment gate](../erk12-f12-balanced-adjacent-twin-old-moment-gate/), [coprime five-site collision](../erk12-f12-balanced-adjacent-twin-five-site-collision/) and [exceptional-site closure](../erk12-f12-balanced-adjacent-twin-exceptional-closure/) to the missing **interleaved** chronologies, including zero pooled ordinary weight. For the seven-raw 12+7 attachment and the genuine scalar/primitive and grade hypotheses of those packets, assume (i) every individual raw ordinary weight is nonzero; (ii) all raw clocks avoid the old nodes and there is exactly one equal pair at a nonterminal clock \(r\), with all other scalar raw clocks distinct; (iii) the raw first covariance row is canonical, with actual terminal clock 1; and (iv) the second deviation \(\eta=\lambda TN-\lambda T^2/2\) is nonzero but has zero total at every scalar clock. Then the order-twelve requirements are impossible for a stage-irreducible method. In the zero-\(\gamma\) case below the two actual RK rows are identical and can be merged exactly. This treats the complementary **pure** branch of the [nonpure single-raw-twin exclusion](../erk12-f12-single-raw-twin-nonpure-second-cap/) wherever both sets of old/source hypotheses apply; in particular it does not extend the nonpure paper's hypotheses to new old banks by assertion.

## The later twin is penultimate; the earlier one may be anywhere

Use zero-based raw indices \(0,\dots,6\). The singleton terminal has \(T_6=1-c_6=0\). Hence \(T_5\ne0\) and
\[
 \eta_5=-\lambda_5T_5^2/2\ne0 .                                  \tag{1}
\]
The pure assumption forces the repeated label to be at \(i,5\) for some \(0\le i\le4\), with \(\eta_i=-\eta_5\); all other entries vanish. For \(n\le10\), \(\eta F_n=0\) says that the two physical values of every actual \(F_n\) element agree, including the chart's three earned primitive payouts. Put
\[
                         \gamma\coloneqq\eta N.                    \tag{2}
\]
It is supported on the **first five raw slots**, one representative of each nonterminal scalar label, with no presumption that the component at the earlier twin is nonzero. The genuine unary/mark derivation gives \(\gamma F_9=0\) just as in the adjacent case.

If \(\gamma=0\), the two complete raw receiving rows \(N_{i,*},N_{5,*}\) agree, including all intervening taps. Their clocks and three primitive payouts agree, so the old columns agree by the original decoder-row formula. Thus the two full stage rows are identical. They can be identified at the earlier position, redirecting uses of the later identical derivative, without making any intervening stage implicit.

If \(\gamma\ne0\), the three original moments on the bush and each lower mode yield the affine polynomials \(p,h_x,h_y\) of (6) in the adjacent-twin paper, now with \(p\not\equiv0\) but with no restriction on \(p(r)\). This uses five distinct scalar nodes, one at each of \(0,\ldots,4\), and \(K\ne0\) there. For any scalar-equal input whose raw outputs agree on the two copies, use the five-by-five matrix on rows and columns \(0,\ldots,4\). This is the **literal leading principal submatrix** of the raw matrix. It is strictly lower triangular, in the correct order, even when the twins are far apart. Later intervening stages have their original taps into the earlier twin; none ever had a tap into slot 5. In each original moment row with a positive reflected power, slot 6 contributes zero, and the two common outputs at \(i,5\) may then be weighted by the pooled ordinary weight \(\Lambda=\lambda_i+\lambda_5\). This is an evaluation identity, not a general claim that unequal raw stages can be merged. No use of the adjacent-only equation \(\lambda_5N_{54}=\Lambda T_5/2\) is valid or needed here.

## Reapply the five- and four-site arguments with the correct ordinary weights

If \(p,h_\alpha\) are independent for either lower primitive, the five-site proof applies to the five distinct scalar nodes. Its proof, verbatim, permits any number of zero weights provided not all are zero: five consecutive zero moments force *every* weight to be zero by the same invertible Vandermonde matrix. Here the four singleton weights are nonzero, even if \(\Lambda=0\). The signed difference \(\gamma\) itself still has \(\gamma D\) equal to the nonzero barycentric row on all five sites; the *ordinary* zero pool does not change this fact. All original grade inclusions and chronological rows in that proof use the literal leading submatrix just identified.

Otherwise every \(h_\alpha\) is proportional to \(p\). Unless \(p\) vanishes at a scalar node \(s\) carrying a genuine lower correction, both lower payouts are proportional to \(K\) on all nonterminal sites and the previously shown Jacobi collapse contradicts independence. There is at most one such exceptional label. If its pooled ordinary weight is nonzero (including when \(s=r\) and \(\Lambda\ne0\)), use the exceptional-site proof with \(s\) now understood as one of the five physical projected donors. All four remaining \(K\) values are nonzero; its four-site Vandermonde contradictions need only that their ordinary weights are not all zero, which holds even if one of them is the zero pool. The equations involving the exceptional coordinate use its nonzero ordinary weight, as required. Placement is handled in its actual projected order.

In the final case, the exceptional site is the twin and \(\Lambda=0\). Both lower payouts agree on its two physical copies. Their only possible differences from the proportional \(K\) values thus drop out of **every** ordinary scalar moment. Equation (2) of the original moment gate still applies, so subtracting consecutive moments removes the terminal term and forces both \(L_\alpha/X\) into the line spanned by \(U_5-J_5\), again impossible.

This exhausts the earlier index \(0,\ldots,4\) and both pooled ordinary-weight cases. It does not exclude a repeated unit clock, additional raw/old contacts, additional raw repeats, a different number of raw stages, dark individual ordinary weights, or a noncanonical first row. No unrestricted stage bound changes.

## Replay

    set -euo pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B placement.py | cmp - placement.log

The rational replay verifies the original first and second row equations, the support of the actual transported difference, and the weighted projection for all five positions and both ordinary pool cases. The abstract five- and four-site contradictions are proved in the two linked packets, not inferred from these finite fixtures.
