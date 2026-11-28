# Ten distinct high labels in the genuine mixed size-five F13 chart

There is no width-fifteen ERK10 continuation over \(\mathbb F_{13}\) in the [regular full-mark genuinely mixed rank-one size-five chart](../erk10-fifteen-f13-genuine-mixed-opening/README.md) with ten distinct nonzero high clocks and the unique endpoint \(x=1\) last in forward order. Only the old origin may be scored among the regular five opening rows. The ten high rows are pure through derivative size four, and have the stated actual size-five tilt. Arbitrary zero individual high scores, including additional zero-score feeders, are retained. This is independent of any nine-label argument and is not an unrestricted F13 stage lower bound.

## Scalar mesh and true tilted-dirt restrictions

Use the [actual full-mark ledger](../erk10-five-opening-rank-one-size-five/README.md): the true size-five tilt \(\widetilde Ef=Ef+\ell(f)\boldsymbol\delta\) with nonzero \(\ell,\boldsymbol\delta\) has
\(\boldsymbol\delta,C\boldsymbol\delta\) in the joint annihilator of \(D_4\) and the five weighted nominal columns. The paid no-\(\sqrt6\) rank-two exit applies in F13, so at ten high rows \(D_4\) has rank three and the raw first reverse primitive is \(K\boldsymbol w=Y\boldsymbol w\). Here \(B\) is the literal strict forward high block, \(K=B^T\) with simultaneous reversal, \(C=\operatorname{diag}(\boldsymbol x)\), and \(Y=I-C\). The last scored high clock must be \(1\); since it is unique, its score is nonzero.

Write \(\boldsymbol u=K(Y\boldsymbol w)-Y^2\boldsymbol w/2\). This actual grade-two defect is nonzero by the paid plateau, and vanishes at the first reverse endpoint. Its seven positive moment tests are \(\sum_x x^j u_x=0\) for \(1\le j\le7\). With \(H(X)=\prod_x(X-x)\) on the ten high labels, these equations give exactly
\[
       u_x=\gamma_x(A+B_0 x),\qquad
       \gamma_x=\frac{x-1}{x H'(x)}.
\]
Indeed at the nine nonendpoint labels this is the usual cofactor vector times an affine numerator, and at the endpoint the equation simply gives zero. The seven probes have full rank by Vandermonde. Every ordinary \(\gamma_x\ne0\). Thus \(\boldsymbol u\) is supported on at least eight ordinary labels, with at most one ordinary zero. The true marked vectors immediately give
\[
             D_3=\langle\boldsymbol u,Y\boldsymbol u\rangle,
      \qquad D_4=\langle\boldsymbol u,Y\boldsymbol u,Y^2\boldsymbol u\rangle .
\]
The displayed vectors are independent on that support; \(D_4\) has rank three, and equality \(D_3=D_4\) would make it invariant under \(K,Y\), hence silent and impossible by the plateau. This argument does not assume a pure \(D_2\) or \(D_3\).

For all ten distinct high labels the two dual directions must satisfy the actual ten linear constraints on \(\boldsymbol\delta\)
\[
 \sum_x w_x x^j\delta_x=0\quad (0\le j\le5),\qquad
 \sum_x u_x x^j\delta_x=0\quad (0\le j\le3).
\]
The extra degree in each case comes from the actual \(C\boldsymbol\delta\) receipt. The two actual square-dirt probes from order nine and ten give
\(\sum_x w_x\delta_x^2=\sum_x w_x x\delta_x^2=0\), with no positivity assumption.

There are 55 anchored scalar supports (origin, endpoint, and nine of the eleven ordinary residues). At each set specify the score at its last numerical site and solve the ten scalar moments on the remaining ten sites. This is a literal affine enumeration because that remaining Vandermonde is invertible. Each support gives 12 choices with a nonzero endpoint score, for 660 score vectors. For each use all 14 projective choices of the nonzero affine numerator of \(\boldsymbol u\). The ten linear dual rows have rank ten in 8,514 and rank nine in 726 cases. On each rank-nine line the square tests are homogeneous and need just one nonzero representative. Exactly **480** combinations remain. In **468** the dirt has one coordinate, there \(u_x=w_x=0\). In **12** the dirt has nine coordinates. No support inference or rank transfer to fields other than \(\mathbb F_{13}\) is asserted.

## Actual first three active reverse rows

In what follows "active" means \(u_i\ne0\), not \(w_i\ne0\). Work with the six actual input columns
\[
  \boldsymbol w,\quad Y\boldsymbol w,\quad Y^2\boldsymbol w,\quad
  Y^3\boldsymbol w,\quad\boldsymbol u,\quad Y\boldsymbol u .
\]
There exist affine \(G,H_1\) and quadratic \(J,N\) with
\[
\begin{aligned}
 K(Y^2\boldsymbol w)-Y^3\boldsymbol w/3&=G(Y)\boldsymbol u,&
 K\boldsymbol u&=H_1(Y)\boldsymbol u,\\
 K(Y^3\boldsymbol w)-Y^4\boldsymbol w/4&=J(Y)\boldsymbol u,&
 K(Y\boldsymbol u)&=N(Y)\boldsymbol u .
\end{aligned}
\]
These are the actual grade-three and grade-four memberships. None requires a pure word of length five.

An ordinary \(u_i=0\) row *before the third active ordinary row* must have \(w_i=0\). There is at most one such inactive ordinary row in the entire tableau. Both of its defect-column reads \(K\boldsymbol u\) and \(K(Y\boldsymbol u)\) are zero. At most two predecessors have nonzero \(u\); their ordinates are distinct, so these two true reads force every tap to them zero, using no weights as divisors. No positive nominal predecessor then remains (the endpoint has \(y=0\)); its true quadratic defect gives \(w_i=0\). A zero-input column is retained at its full physical index; no conclusion is drawn about its taps in other tree tests. In particular ordinary \(w_i=0,u_i\ne0\) inputs are not invisible.

Let \(a,b,c\) be the ordinates of the first three active rows; superscripts here are literal powers in the residue field. At \(a\) there is no preceding positive nominal input, and
\[
 u_a=-a^2w_a/2\ne0,\qquad G(a)=2a/3,\quad J(a)=a^2/2,
                     \qquad H_1(a)=N(a)=0.
\]
This fixes the scale of the projective \(\boldsymbol u\) line; \(w_a\ne0\) is earned. Any zero-\(u\) row before \(c\) contributes zero to all six columns, though still present at the actual physical index. At \(b\) the only positive nominal predecessor is \(a\). Put \(S_b=b^2w_b/2+u_b\). Its true tap to \(a\) is \(S_b/(aw_a)\). Hence
\[
\begin{aligned}
 H_1(b)u_b&=-aS_b/2,&
 G(b)u_b&=aS_b-b^3w_b/3,\\
 J(b)u_b&=a^2S_b-b^4w_b/4,&
 N(b)&=aH_1(b).
\end{aligned}
\]
These formulas and the two values at \(a\) determine both affine functions. In particular \(w_b=0\) is allowed.

At \(c\), the true taps \(k_a,k_b\) to the two active donors must simultaneously pay three reads:
\[
  aw_a k_a+bw_b k_b=c^2w_c/2+u_c,\qquad
  a^2w_a k_a+b^2w_b k_b=c^3w_c/3+G(c)u_c,\qquad
  u_a k_a+u_b k_b=H_1(c)u_c.
\]
They determine the taps uniquely if consistent. If \(w_b\ne0\), the first two rows have rank two from the distinct nonzero ordinates. If \(w_b=0\), the first fixes \(k_a\) and the true defect read fixes \(k_b\) using \(u_b\ne0\), while the unused nominal equation is checked. No division by \(w_b=0\) occurs. The endpoint column pays the constant read independently because its score is nonzero and its other inputs vanish. The two remaining actual reads set \(J(c),N(c)\) and thereby determine both quadratics.

## Exact literal read search

For every scalar seed enumerate all first three active ordinary labels and all possible earlier positions of the sole inactive ordinary label (only when both its inputs are zero). Any inactive label whose position is later is allowed there with its actual score. Normalize the nonzero line by its first active ordinate. The three strict anchor solves above are exact; after them \(G,H_1,J,N\) are fixed. For each succeeding physical label test the six actual read identities together using every literal strict predecessor:
\[
 (y_i w_i,\ y_i^2 w_i/2+u_i,\ y_i^3 w_i/3+G(y_i)u_i,\
      y_i^4 w_i/4+J(y_i)u_i,\ H_1(y_i)u_i,\ N(y_i)u_i).
\]
All possible affine raw rows are represented by this membership condition. Unknown row taps need not be fixed when testing subsequent rows because their six input profiles are already fixed by the actual graded values. This is an exact necessary filter on literal matrices, not a pooled substitute and not a claim of sufficiency for all ordinary order conditions.

The 468 singleton-dirt seeds permit 9,504 calibrated first-three active choices and 38,016 physical prefixes of length five. The 12 multicolor seeds permit 400 calibrated first-three choices and 48 physical prefixes of length five. **Neither family has any physical prefix of length six.** The primary C++ replay reduces the actual six-row equations; the separate Python replay computes membership in the raw literal column spans and uses a general two-by-two minor for the third anchor. They give byte-identical scalar counts. No order-ten tableau or Hensel lift is inferred.

## Reproduction and formal scope

    sha256sum -c sources.sha256
    python3 -B seeds.py | diff -u scalar.log -
    bin=$(mktemp)
    g++ -O3 -std=c++17 reverse.cpp -o "$bin"
    "$bin" < seeds.txt | diff -u reverse.log -
    python3 -B audit.py | diff -u independent.log -
    rm -f "$bin"
    lean --threads=1 ERK10MixedTenAnchors.lean

The portable Lean module checks the generic cleared first-two-active inactivity cancelation, the true second-anchor ratios and the third-anchor weighted or score-zero donor solve. It checks on stock Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1 with standard axioms. The rooted-order adapter, exact scalar seed enumeration and reverse replay are mathematical and computational, not a complete kernel-native order floor.
