# Complete real DIRK14 exclusion of the original rank window (13,14,19)

**Theorem.** No original real ordinary lower triangular Runge–Kutta tableau of order fourteen and physical width twenty has genuine rooted-stage ranks
\[
                         (e_6,e_7,e_{11})=(13,14,19).
\]
This is a join of previously proved chronological and invariant-space results. It covers every possible fifth and fourth adjoint rank, both ordinary moving-coupling values, arbitrary terminal clock, repeated clocks, and individually signed or zero weights. The theorem alone does not change the unrestricted real DIRK14 interval of 20–21.

## 1. Original rank alternatives

Grade is rooted order minus one. Write \(E_j,F_j\) for the true numerical and pure stage spaces, \(M_j=\operatorname{Ann}E_{13-j}\), \(U_r\) for the maximal clock-invariant subspace of \(M_6\), and \(U_f\) for the corresponding subspace of \(F_6\). Set \(k=\dim U_r,z=\dim U_f\). The [forward core and coupling theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) gives \(z\le3\), the original moving coefficient bands, and the dichotomy for multiplication by the ordinary weight vector: it has either zero or nonzero moving coupling. In particular no assumption about individual weight signs or numerical pools is made in setting up that dichotomy.

Here \(\dim M_2=1,\dim M_6=6\); the genuine intermediate rank gains are strict in this window. There is a single double gain among the four steps from \(M_2\) to \(M_6\). Thus \(\dim M_4\in\{3,4\}\), and if it is three, then \(\dim M_5\in\{4,5\}\).

## 2. All reverse invariant ranks except two

* \(k=0\) is excluded by the [whole cyclic rank-nineteen theorem](../dirk14-width-twenty-unmarked-rank-nineteen-cyclic-exclusion/README.md).
* \(k=1\) is excluded by the [rank-one completion](../dirk14-width-twenty-rank-nineteen-k1-nonzero-third-fourth-complete/README.md), using its linked zero-coupling and rank-four predecessors and its new rank-three nonzero-coupling part.
* \(k=3\) is excluded by the [rank-three completion](../dirk14-width-twenty-rank-nineteen-gaussian-third-pivot-exclusion/README.md). Its Gaussian rank-three fourth result closes zero coupling there, its pinned rank-seventeen theorem closes nonzero coupling there, and its pinned general rank-sixteen theorem covers either coupling when \(\dim M_4=4\). Here rank sixteen or seventeen refers to \(e_9\), not a reverse or physical rank.
* \(k\ge4\) is excluded by the [whole rank-four reverse bound](../dirk14-width-twenty-rank-nineteen-reverse-core-four-exclusion/README.md), which gives \(k\le3\).

## 3. The four cells at reverse invariant rank two

At nonzero coupling, the [rank-three fourth completion](../dirk14-width-twenty-rank-nineteen-k2-nonzero-fourth-rank-three-complete/README.md) treats \(\dim M_4=3\). The [origin completion](../dirk14-width-twenty-rank-nineteen-k2-final-nonzero-origin-closure/README.md) treats \(\dim M_4=4\). The second theorem's title refers to two residual forward geometries, but its scope already includes every nonzero-coupling fourth-rank-four case with \(k=2\), by its pinned reduction. Neither application assumes that \(U_r\) is contained in \(M_3\) as an additional premise.

At zero coupling the [coupling-independent small-forward theorem](../dirk14-width-twenty-small-forward-coupling-independent/README.md) excludes \(z\le1\). If \(z=2\), its parts 2–3 imply \(F_3=U_f\) and \(M_3=U_r\), and the [Gaussian third-adjoint theorem](../dirk14-width-twenty-rank-nineteen-k2-third-contains-core-gaussian-exclusion/README.md) gives a contradiction. Thus only \(z=3\) needs consideration.

* For \(\dim M_4=4\), the [three-dimensional forward core theorem](../dirk14-width-twenty-rank-nineteen-k2-rank-four-three-forward-core-complete/README.md) directly excludes zero coupling at \(z=3\), including Gaussian or unweighted complements.
* For \(\dim M_4=3\) and \(U_r\subset M_4\), the genuine degree cap is \(M_3\subset U_r+\mathbb R\eta\), with moving head \(\eta\) at at least six effective labels. Any nonzero moving component in \(M_3\) and its first actual clock multiple give two independent classes in \(M_4/U_r\): their constant and affine coefficients are independent on those labels. But \(M_4/U_r\) has dimension one. Hence \(M_3\subset U_r\); strictness from \(M_2\) gives equality and the same Gaussian third-adjoint contradiction.
* For \(\dim M_4=3\) and \(U_r\not\subset M_4\), §3 of the [actual clock dispatch](../dirk14-width-twenty-rank-nineteen-k2-rank-three-clock-dispatch/README.md) shows that after projecting the genuine \(M_2\) line, the remaining local complement is non-Gauss and actually weighted. It may be at reflected zero; no elimination of a head-silent weighted origin is needed here. Sections **1 and 2 only** of the [last-double proof](../dirk14-width-twenty-rank-nineteen-k2-zero-last-double-complete/README.md) now bound \(z\le2\) for **both** fifth ranks. Specifically its exact \(s_0\ne0\) test uses the clock dispatch (if the original complementary clock \(s_0=0\), the reflected complementary clock is one and there is no other weighted origin). Its nonzero complement functional \(\mu\) gives \(F_4=(U_f+w\mathcal P_{3-z})\cap\ker\mu\) using the actual \(BF_4\subset M_4\cap U_r=M_2\). For \(z=3\), either \(\mu|_{U_f}=0\) yields the independently impossible invariant fourth, or the genuine forward constant-head cubic detector gives an early base-live origin where the projected head vanishes. In the latter case the missing \(U_f/F_3\) line is at \(s_0\ne0\), so the actual \(L_7(c)\) identity at original zero contradicts \(L_7(0)\ne0\). These ingredients do not use the separate \(M_5\cap U_r\) assertion or the terminal trim in that packet. The conditional \(f_5=4\) inference at the end of its §1 and its subsequent fifth-specific sections are not invoked. The bound \(z\le2\) contradicts \(z=3\).

These exhaust the original rank window.

## Dependency and replay scope

The rank and coupling inputs concern original numerical spaces. The cyclic, rank-one, rank-three and rank-four endpoints are independent of this join; the rank-two endpoints have only the listed specific coupling and fourth-rank hypotheses. The two mixed rank-two transfers use only the band/clock advance or the early complement calibration, not any prior assertion that this width-twenty rank window is empty. Any older real **width-nineteen** exclusion used in an endpoint proves a different statement about physical stage count, and this join is not used there. The terminal-one or nonterminal shape in another rank window is not a dependency.

Both replay modes verify the direct manifest bytes and all files named by them. The twelve pinned endpoints' own default and direct replays were separately checked against their transcripts. No blanket compatibility of every historical transitive checkout is claimed. This is a mathematical case join, not a new Lean-native tableau certificate.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
