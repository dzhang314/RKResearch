# The cleared reverse square excludes the regular \(t=60\bmod61\) fibre

**Theorem.** In the regular real nineteen-stage, order-twelve, silent-literal-origin, distinct/distinct genuinely coupled radial harmonic-cubic \(r\ne2\) chart, there is no actual solution with a place over 61 at which \(t\) is integral and has residue 60. An earlier unordered pair and its match genuinely survive the first-eight projections in one residue component; the **original literal reverse** equation excludes them after clearing the ratio denominators. This treats both affine branches for this fibre. It is not a global \(F\) exclusion, another congruence claim, or a change to the unrestricted real ERK12 interval **19–20**. Written characteristic-zero proof with exact replay, not native Lean.

## 1. Use a denominator-free equation at the literal match

The [literal reverse theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-literal-reverse-pair/README.md) fixes the matched original stages 15 and 16. Use reflected clocks \(\tau=1-c_{18}\), \(\upsilon=1-c_{17}\), \(\rho=1-c_{16}=1-c_{15}\), and write \(P_*,q_*,\mathcal S_*\) for the three forward square coefficients evaluated at the normalized match. Define the numerator and denominator of the true stage-16 ratio as
\[
    N\coloneqq 3\rho^2-4\rho(\tau+\upsilon)+6\tau\upsilon,\qquad
    D\coloneqq \tau\rho(\rho-2\upsilon).
\]
All factors in \(D\) are nonzero on the actual tableau, and \(P_*\ne0\) by the fixed-root prohibition for doubles. With its actual coupling \(\eta\ne0\), substitution of \(V_{16}=\mathcal S_*+\eta P_*N/(\rho D)\) into the true square gives the exact identity
\[
          \eta\rho\,\mathcal S_*ND+\eta^2P_*N^2-\rho^2q_*D^2=0.
\]
It is this cleared equation, not the quotient \(N/D\), that can be reduced at a place with \(\bar\rho=0\). In fact the reduced equation at such a place requires \(36\bar\eta^2\bar P_* \bar\tau^2\bar\upsilon^2=0\).

For a fixed actual terminal clock and its head, the earlier exact equations determine \(\eta\) without assuming that head is nonzero. The cleared equation is a polynomial of degree at most two in \(\upsilon\), and it is nonzero when \(\tau,\rho\) are the distinct actual nonzero clocks: the linear polynomials \(N,D\) in \(\upsilon\) have determinant \(2\tau\rho^2(\rho-\tau)\ne0\), and the coefficient of \((N/D)^2\) before homogenizing is \(\eta^2P_*\ne0\). Thus there are at most two possible stage-17 clocks for each specified stage-18 candidate and true match. In a [rank-four nonzero-affine reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-prefix-match/README.md) of \(a_8,c_8\), the norm hull after removing the first ten slots and the known match has degree four. The four remaining physical clocks are pairwise distinct: a repeated new clock other than the match would give a second zero of nonzero affine \(\ell\), and a repeated earlier clock would be a triple. At a root not among older labels their heads are \(-c_8/a_8\); at an old singleton repeat the distinct late head is \(\mathcal S-H/I\). The first is valid because \(a_8=0\) there would force \(c_8=0\) and hence a double; the second uses the two roots of the same true square with the earlier head known. This gives at most four choices of stage18 and then at most two of stage17 for that recovered prefix. No uniqueness of the grade-eight recovery is inferred in a lower-rank representation. The arithmetic below uses a fixed-pair unit solve and does not need a rank-four assumption.

## 2. Reduce the original first-eight and both affine branches

In the regular chart \(t,r\) are algebraic. At the indicated place \(F(t,r)\) has unit degree-36 leader, so \(r\) is integral. Its reduction factors into seven simple factors of degrees \(1,1,1,2,2,7,22\). For each factor the replay verifies the affine tenth recovery denominators and original regular lower and old-rank checks, including a unit-led original quartic \(U\). Thus the true unordered pair clocks are integral. Six factors have a nonzero [unordered-pair scalar](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection/README.md#3-unordered-pair-guards-and-a-scalar-projection), excluding all their geometric residues regardless of the later affine branch. This uses arithmetic in each residue field, not a selected root in an unfounded embedding.

In the remaining \(r=33\) component the [zero-affine first-eight matrix](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-prefix-gate/README.md#2-the-zero-affine-branch-has-three-doubles-and-an-early-rank-test) has rank three, excluding the identically-zero affine branch. The surviving pair line reduces to \(2+16S=0\); it fixes \(S=38\) at the residue even if the coefficient of the product was nonzero in characteristic zero. The two quartic-divisibility remainders have common product root \(39\), and the pair \(X^2-38X+39\) is squarefree and avoids the old labels and their divided head guard. The residue loses a nonzero \(p_0\)-value from the true grade-seven calibration; neither the reduced cross product nor any equation used below divides by that value. There is no appeal to residue ordering of the two roots.

For this fixed pair the [small match projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-nonzero-affine-prefix-match/README.md) has rank three and its full-degree-three scalar minor has unit leader. This proves the true normalized match integral: actual minors have degree at most three for the fixed pair and the computed coefficients are their reductions with checked units. The joint match gcd in this residue is \(X+1\), hence \(\bar\xi=-1\). At that residue the five-by-three system for the true \(\lambda\) and affine \(k\) has unit rank and unique solution, so the genuine normalized \(a_8,c_8\) are also integral there without using a ten-site early rank hypothesis. The real full pair and genuine same-clock rank are not inferred from any numerical coincidence at the place.

## 3. Apply the cleared equation to all remaining physical assignments

The norm of those true \(a_8,c_8\) has full degree sixteen and unit leader in the residue. Remove the ten old physical factors (double at 2) and the known match double by exact monic division; it follows that all four remaining true clocks are integral. Their monic quartic reduces to
\[
                        X^4+10X^3+24X^2+56X+16.
\]
The replay checks it is squarefree and coprime to all old and matched labels, and to \((1-tX)qP a_8c_8\). Thus at any assignment of physical17 and18 both reflected factors are units. The true terminal is a singleton with integral unit head \(-c_8/a_8\), and \(q\) is a unit there. The exact terminal relation \(\eta V_{18}=-\tau^2 q(X_{18})\) then makes \(\eta\) integral and a unit. These checks apply to all geometric roots of the quartic and need no splitting choice. At the match \(P_*\) reduces to one, while its reflected clock reduces to \(1-\bar t\,\bar\xi=0\).

Now reduce the **cleared** reverse square of §1. The surviving term \(36\bar\eta^2\bar P_* \bar\tau^2\bar\upsilon^2\) is a unit, contradiction. In particular we did not assert that the true match was a numerical unit, discard its genuine nonzero \(\rho\), or divide by its vanishing residue ratio denominator. All seven factors and both genuine affine possibilities have been covered at this one residue fibre.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
