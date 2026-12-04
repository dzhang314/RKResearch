# A rational 19-stage order-ten inlet with a genuine half-contact

This uses the exact nine-row rational forward bank of `erk12-twenty-f9-r4-radau-eleven`, scaled by \(1/2\), and a new ten-row honest suffix. It is not obtained by changing the fixed twenty-stage witness at its old clocks. The literal penultimate suffix clock is \(1/2\), the forward half-contact absent from that witness's scalar mesh. The terminal and one earlier suffix clock both equal 1. The construction is a rational ordinary method of exact order ten, not order twelve and not a new stage-count bound.

## Scalar rule and actual low-profile attachment

The scalar rule has the eleven distinct nodes listed by the verifier. Apart from one node they are prescribed rational numbers. Solving the degree-eleven Gaussian moment of the nodal polynomial determines the last node as \(\int XN/\int N\), where \(N\) is the polynomial having the other ten nodes. The ordinary cardinal weights then pay all degrees through eleven. Assign the endpoint and midpoint weights at 0 and \(1/4\) to their forward rows, put late mass 1 at clock 1 and subtract it from the earlier mass at that clock, and put all other scalar weights on the actual suffix rows. The old forward \(1/2\) row is output-silent; the new one has nonzero weight and nonzero causal taps.

Let \(B\) be the strict suffix block and \(D\) the rational quartic decoder. Its forward taps are \(I_{c_i}D-\sum_{j<i}B_{ij}D(c_j)\), so every suffix derivative is truthful through child size five. For \(F_t=(t!/|t|)\boldsymbol\Phi_t\), the discrepancy of a short-child source is \(h_t=X^{|t|-1}-D(X)F_t^{\rm forward}\). The exact forward contact equalities at \(0,1/4,1/2\) show that the first high host conditions are
\[
 b_SC^s B h(c)=\int_0^1 X^s I h(X)\,dX.
\]
Use their computed cumulative polynomial spaces \(H_d\); \(H_6\) is spanned by \(K\) and \(K(4X-1)^2\), and \(H_d=K\mathbb R[X]_{\le d-4}\) for \(7\le d\le11\), with \(K=X(X-1/4)(X-1/2)\).

Let \(q_s=b_SC^sB\). Force \(q_0=b_S(I-C)\) and let \(q_1\) equal its ideal density \(b_S(I-C^2)/2\) except at the late \(1/2\) coordinate, where causality forces \(q_1=q_0\) coordinatewise. Force the late \(1/2\) tap row \(B_8\) (zero-based) to annihilate \(H_9\). The resulting rational stage prescription leaves the next marked residual supported exactly on the contrast of the two \(1/2\) stages.

## Rational direction paying order ten

On the first eight suffix donor clocks put
\[
 \eta_j=\frac{1+t c_j}{K(c_j)N_8'(c_j)},\qquad
 t=-\frac{71054947347147640}{62326072000808239}.
\]
Here \(N_8\) is their nodal polynomial. Prescribe the late contact row to be a multiple of \(\eta\), and require \(\eta(Bh)=0\) for the two genuine \(H_6\) modes. This is a rational linear system of coefficient rank 43 on the 45 strict taps. It leaves two free parameters and a nonzero actual contact amplitude.

The special direction is explained by the next adjoint. Its difference \(q_2-b_S(I-C^3)/3\) on earlier suffix coordinates is exactly a multiple of the genuine contact tap row; the remaining discrepancy is supported on the one late contact coordinate. Because \(D(1/2)\) is the literal forward-half evaluator, the full functional is a combination of the difference of the two half incoming rows and the difference of their evaluation rows. Thus the order-ten comparisons commute with the already imposed half-contact equalities. The verifier checks this alignment exactly, as well as both genuine rooted recursions for all 7,813 trees through twelve. All 1,205 weights through ten are correct. The methods fail at eleven. The two half stages first differ at grade nine, so they are not literally duplicated stages.

## Why this fixed mesh and direction cannot reach order eleven

Let \(E^\mathsf T\) be late-half minus forward-half evaluation. In this chart \(b^\mathsf T CA-b^\mathsf T(I-C^2)/2=\delta E^\mathsf T\) with \(\delta\ne0\). Order eleven would therefore force \(E^\mathsf T F_t=0\) through size nine, by comparing the elementary weights that add the marked outer root and its scalar leaf counterpart. In particular the original unary extensions of hosts containing \(H_7\) give the requirements \(B_8 B h=0\); hosts containing \(H_6\) with an additional inner leaf give \(B_8 C B h=0\). To see that these are the original comparisons, subtract the two half incoming rows. On a marked host their scalar polynomial difference from \(|t|X^r I h_t\) vanishes at all three literal forward contacts and has degree at most seven; the contact row kills that polynomial in \(H_9\).

Across the two remaining taps those six necessary equations are linear, since the contact row itself is fixed. They have exact coefficient rank two and augmented rank three. Thus the fixed rational mesh and prescribed contact direction cannot reach order eleven. This does not exclude separate choices of clocks or contact direction.

Replay in Python with python-flint and `RK_RESEARCH_DIR` set to the canonical research tree. No Lean-native claim is made.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python3 -B replay.py | cmp - replay.receipt.txt
