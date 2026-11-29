# The literal star fifth reconstructs the shape with either given terminal

In the ten-stage, single-quadratically-defective-first, actually reverse-live silent-eighth, mixed-quintic/quadratic-reverse **star** chart, both ordered pairs of physical rows
\[
              (W_4,W_0(z)),\qquad (W_4,W_1(z))
\]
have **rank two** at every actual tableau. Here \(W_4\) is the literal fifth profile; \(W_0,W_1\) are respectively the last- and penultimate-stage ratio rows. Thus either cross product is a globally valid reconstruction of the true homogeneous shape \((1,\rho,\eta)\) on this real chart. Its first and third coordinates are nonzero since the true shape has first coordinate one and \(\eta\ne0\). This strengthens [rank exactly two for the three rows collectively](../sdirk-eight-silent-eighth-star-unique-shape-rank/README.md). It does not assert independence of the two terminal rows by themselves, exclude generic rank two, or change the unrestricted real stage interval **10–11**.

## The actual projected parents

Use the [physical five-row pencil and its true unit list](../sdirk-eight-silent-eighth-star-four-gauss-contacts/README.md). Stages 2–10 have distinct clocks; only stages 1 and 8 are ordinarily silent, stage 8 is actually reverse-live, and physical 1 alone is quadratic-defective. The original mixed shape and reverse numerator may share roots. The strict diagonal is \(g\), the normalized fourth is \(s\), and the actual noncubic fifth is \(y=(3s-1)/2\). The [cubic alternative is closed](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-regular/CUBIC-STAR-EXACT-COVERAGE.md); the ordinary fourth and fifth are nonholes. Write \(W_j(z)=A_j+zB_j\), for \(j=0,1\), and \(F=W_4\). The four remaining row labels mean the same literal rows as in the cited five-row construction. Coefficients are in \(K=\mathbb Q(t,u)\), \(2t^2=1\), \(u^3-4u^2-u+2=0\); the degrees two and three imply disjointness.

Fix one \(j\) and put \(d=1-j\). If its pair has rank at most one, the following three parents vanish, even if the terminal row vanishes:
\[
 Y=\det(F,A_j,B_j),\quad L_{01}=(W_j)_0F_1-(W_j)_1F_0,\quad
 L_{02}=(W_j)_0F_2-(W_j)_2F_0 .
\]
Let \(m_{abc}\) be the maximal minor on the indicated rows (in increasing order). At a true shape all maximal minors vanish, without any pivot choice. Use the three further parents
\[
 Q_0=\operatorname{Res}_z(L_{01},m_{d24}),\quad
 Q_1=\operatorname{Res}_z(L_{01},m_{d23}),\quad
 Q_2=\operatorname{Res}_z(L_{02},m_{d23}).
\]
Throughout, a symbol also names its true-unit-deflated polynomial. For both endpoints the [literal exact replay](exact-replay.txt) prints the full multiplicities of every removed gap, the genuine fourth amplitude \(H_4(s)\) and the [exact physical head-graph pivot \(D(s)\)](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth). No Gaussian value, fifth slope, other unknown amplitude, or coordinate of a cross product is divided. All removals are polynomial divisions in the exact coefficient field, not inferred from a good prime. The fixed ratio degrees in the three Sylvesters are \((1,2),(1,4),(1,4)\). Their common-root implication is valid even if a specialized leading coefficient disappears. The \((g,s)\)-bidegrees are \((9,3)\) for \(Y\), and \((34,17),(57,25),(69,33)\) for \(Q_0,Q_1,Q_2\).

## Original-field projection, cofactor and residual algebra

Write \(P_i=\operatorname{Res}_s(Y,Q_i)\). For each endpoint there is a verified identity in \(K[g]\)
\[
      P_0=g^{10}G_0(g)^3K_{209}(g),\qquad \deg P_0=255.
\]
Here \(G_0\) is the **first** rational irreducible degree-twelve factor in the [rank-zero field ledger](../sdirk-eight-silent-eighth-star-unique-shape-rank/README.md#exactly-two-candidate-fields-for-total-fifth-row-loss); it is not assumed to be a physical unit. To construct the exact degree-255 parent efficiently, let \(a=[s^3]Y\), \(m=17\), and pseudo-reduce \(a^{m-2}Q_0\) to the quadratic \(U\) modulo \(Y\). The exact five-by-five Sylvester determinant is \(\operatorname{Res}(Y,U)=a^{2(m-2)}P_0\) by the root-product identity over \(K(g)\). The division, clearing factor, and final factorization are verified by multiplication in \(K[g]\). No assertion \(a(g)\ne0\) is made at a physical solution. The cap \(\deg_g P_i\le9\deg_sQ_i+3\deg_g Q_i\) is respectively \(255,396,504\); all three are attained at both residue places.

At each of \((p,t,u)=(1129,203,238),(1783,79,191)\), \(K_{209}\) retains its full degree. The running gcd degrees with \(P_1,P_2\) are \(209,24,0\); the single sum \(P_1+P_2\) is already coprime to \(K_{209}\). The source reduces the sum **only modulo \(K_{209}\)** for the short Bézout certificate. Because its leading coefficient is a unit at the chosen place, polynomial division has integral coefficients there and specializes correctly. The fixed outer Sylvester is nonzero in characteristic zero; since \(g\ne0\), any physical point must therefore have \(G_0(g)=0\). This uses the reductions of defined polynomials, not an assumption of good reduction of an unknown tableau.

For each terminal separately, over the *entire* degree-twelve algebra over \(K\), the exact cubic identity is
\[
              Y=(s-s_0(g))C_j(s)\pmod {G_0},\qquad \deg_s C_j=2 ,
\]
where \(s_0\) is the known degree-eleven polynomial from the rank-zero field ledger. The univariate polynomial \(T_j(g)=\operatorname{Res}_s(C_j,Q_0)\) has unit gcd with the **whole** \(G_0\) at both places. The full degrees 12 of \(G_0\), 2 of \(C_j\), and 17 of \(Q_0\) are checked before reducing \(T_j\bmod G_0\). Consequently the fixed characteristic-zero outer resultant cannot vanish: no component mixes an admissible root of \(G_0\) with a common finite root of \(C_j,Q_0\), even if the coefficient fields intersect. The only remaining possibility is the actual \(s=s_0(g)\). This is the exact lost-fifth-slope case, independently impossible on all 24 real embeddings by the two [real terminal sign replays](../sdirk-eight-silent-eighth-star-unique-shape-rank/README.md#real-root-isolation-and-independently-verified-terminal-signs). Both proportionality alternatives are thus excluded.

## Replay and formal scope

Use python-flint 0.9.0: run `python3 pivots.py` and `python3 direct.py`. The first reuses the checked physical graph and accepts `--graph PATH` and `--vectors`. The second independently assembles the literal fourth/fifth graphs from physical taps over 1783, constructs the two sets of bivariate parents by interpolation on 72 diagonals, and regenerates [the same four full Bézout-vector digests](independent-replay.txt) without importing a symbolic graph or eliminant. The [four kernel-checked Bézout identities](../../lean/RKCert/ReviewedNative/SDIRK8StarBothTerminalFifthPivots.lean) over 1129 pass [all four stock Lean versions](portable-replay.txt). The characteristic-zero determinant and physical-to-polynomial arguments are exact mathematical/source proofs, not asserted as end-to-end Lean theorems.
