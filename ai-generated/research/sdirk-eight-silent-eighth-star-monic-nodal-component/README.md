# Monic ordinary weights eliminate a full star clock component

For the [ten-stage strict SDIRK8 mixed-quintic, quadratic-reverse, single-defect silent-eighth **star** chart](../sdirk-eight-silent-eighth-entire-star-finite/README.md), the exact lifted clock parent splits into bidegrees **(9,3)** and **(22,12)**. The entire first component is impossible, including its real exceptional fields. On the second, the actual monic ordinary nodal polynomial and the original terminal derivative reduce the upper bound to **135 actual clock pairs**, and hence **1,080 entire tableaux** per fixed real base embedding. These are upper bounds, not an enumeration of actual methods. In particular all four real roots of the degree-twelve exceptional diagonal are now excluded on the **entire** star chart. The unrestricted real stage interval remains **10–11**.

## A monic physical moment fit which cannot disappear into a zero signed cofactor

Use the preceding chart's physical nomenclature and [exact guarded geometry](../sdirk-eight-silent-eighth-star-four-gauss-contacts/README.md). The ordinary nodes of the initial nonfirst block are \(e=a,b,q,q_5\) (stages 2–5); they are distinct with nonzero ordinary weights and nonzero actual amplitudes \(h_a,h_b,H_4(s),h_5\). The two [rear ordinary pegs](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap) are \(c,x\). The sixth/seventh may still be true shared holes; no division by an amplitude there is used. Put
\[
 E_4(X)=\prod_{e=a,b,q,q_5}(X-e),\qquad Q_4=D_8/E_4.
\]
The actual \(D_8\) is monic, so \(Q_4\) is monic of degree four and vanishes at \(c,x\). Let \(I(f)=\int_0^1 f(t)\,dt\), understood as the rational moment functional, and \(W_D(e)=I((D(e)-D(t))/(e-t))\). By the eight-node ordinary quadrature through degree seven, \(W_{D_8}(e)=b_eD_8'(e)\). The [original signed, ordinary, and profile reads](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-tail-loss/README.md#actual-rank-two-tail-loss-and-signed-cofactor) give
\[
      h_e^2 W_{D_8}(e)=\mu S(e),\qquad \mu\ne0.
\]
Interpolating an arbitrary cubic \(f\) at the four early pegs consequently gives
\[
 I(Q_4 f)=\mu\sum_e \frac{S(e)f(e)}{h_e^2 E_4'(e)}.
\]
Let \(V_S\) be the unique cubic representing the sum against \(I\), so \(I(V_S f)\) is that sum. The cubic moment Gram matrix is the nonsingular four-by-four Hilbert matrix. Orthogonality and monicity then give **the original monic identity**
\[
                 Q_4=\ell_4+\mu V_S .
\]
No positivity of quadrature weights, monicity of a trial projective shape, or division by a trial matrix minor is used. In particular \(V_S(c),V_S(x)\ne0\) on every true solution, since [both rear Gauss contacts are excluded](../sdirk-eight-silent-eighth-star-four-gauss-contacts/README.md) and \(\mu\ne0\).

Use the additional **static** shape row
\[
 W_6:\quad \ell_4(x)V_S(c)-\ell_4(c)V_S(x)=0.
\]
In the [true seven-row indexing](../sdirk-eight-silent-eighth-entire-star-finite/README.md#a-second-genuinely-signed-fifth-row), \(W_0,W_1\) are the rear ratio rows, \(W_2,W_3\) the signed rear and derivative, \(W_4\) the actual fifth profile and \(W_5\) its signed ordinal mate. The source does not divide these rows by the new true rear values. Write \(E=4E_A\), \(M=E h_5\) for the [true fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth). The true star has \(J(s,y)=0\), \(R_A=R_\tau=1/4\), so the cross identity gives \(E_A=E_\tau\), and their simultaneous vanishing is already excluded. Also the [true noncubic fifth is not an ordinary hole](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-noncubic-fifth-hole/README.md), hence both \(E,M\ne0\).

Explicitly, with normalized early sites \(Y=(A,B,s,y)\), use the common nonzero scale \(w=g^3\mathcal V(Y)H_4(s)^2M^2\). In \(wV_S\), the kernel coefficient at each physical \(e_i=gY_i\) is
\[
 (-1)^{3-i}\mathcal V(Y\setminus Y_i)\,H_4(s)^2M^2/h_i^2
 \quad (i=0,1,2,3).
\]
For the last term this is written \(H_4(s)^2E^2\) times the deleted Vandermonde; for the fourth physical stage it has \(M^2\). The cubic reproducing kernel is \(1+12\ell_1(X)\ell_1(e)+180\ell_2(X)\ell_2(e)+2800\ell_3(X)\ell_3(e)\). Evaluating each of the three basis shapes gives the actual polynomial row \(wW_6\) with no remaining unknown divides. As a cross-check the direct replay instead solves the four Hilbert moments in the monomial basis.

## A complete exclusion of the smaller exact factor

Let \(N,J\) be the preceding [two bivariate clock cuts](../sdirk-eight-silent-eighth-entire-star-finite/README.md#two-global-clock-cuts-without-selecting-a-local-kernel-chart) of bidegrees \((31,15),(44,21)\). Over \(K=\mathbb Q(t,u)\), there is an exact identity \(N=C_9 C_{22}\) where the bidegrees are \((9,3),(22,12)\). The file [factor.py](factor.py) specifies all 112 rational scalar terms in its cubic-field coefficients (indexed by powers of \(u,g,s\)); the original-field code verifies exact division and multiplication, not just residue factorization. Irreducibility of the factors is unnecessary. On the chart \(C_9=0\), the exact univariate projection is
\[
 \operatorname{Res}_s(C_9,J)=g^{10}G_0^3K_{275},\qquad \deg_g=321 .
\]
The replay forms the cubic remainder-norm determinant by the [fixed-size symbolic pseudo-reduction](../sdirk-eight-silent-eighth-star-both-terminal-fifth-pivots/README.md#original-field-projection-cofactor-and-residual-algebra) and checks multiplication back. Here \(G_0\) is the earlier first irreducible rational degree-twelve factor. It is split off, **not assumed a unit**.

For a second necessary projection, form the **raw** maximal minors \(A=m_{046},B=m_{346}\); these have \((g,s,z)\) degrees \((38,38,1),(49,46,2)\). They vanish on every true shape whether or not a pair involving \(W_6\) loses rank. Define \(Z=\operatorname{Res}_z(A,B)\) in fixed degrees \((1,2)\), and use a fixed \(s\)-bound 122 for \(Z\). At the two simple split places \((1129,203,238),(1783,79,191)\), the true \(z\)-degrees stay 1 and 2. For any actual \(g,s,z\), \(Z(g,s)=0\), even if a specialization drops leading degree. With no optional deflation, the fixed \(s\)-projection of \(C_9,Z\) is coprime to the entire degree-275 \(K_{275}\) at both places. The original cubic retains its fixed \(s\)-degree; if the computed \(Z\) degree is \(d<122\), its finite resultant is multiplied by the appropriate \([s^3]C_9^{\vphantom1}\) to the power \(122-d\). The degree-275 parent retains its entire leading term; reducing the second parent modulo this first one is therefore legitimate at the base place. The fixed outer resultant is nonzero before specialization.

For the remaining degree-twelve case, in the entire \(G_0\)-algebra one has \(C_9=(s-s_0(g))D_2\), with \(D_2\) quadratic and \(s_0\) the known degree-eleven polynomial from the [rank-zero field calculation](../sdirk-eight-silent-eighth-star-unique-shape-rank/README.md#exactly-two-candidate-fields-for-total-fifth-row-loss). This congruence is checked exactly. At both places \(\operatorname{Res}_s(D_2,J)\) has gcd one with all of \(G_0\); the input \(s\)-degrees 2 and 21 and the outer degree 12 are preserved. Thus irrespective of splitting of the degree-twelve algebra, the only possible physical fourth is \(s=s_0(g)\). That is a true forbidden double fifth-slope loss, and the [24 independent rigorous real sign evaluations](../sdirk-eight-silent-eighth-star-unique-shape-rank/README.md#real-root-isolation-and-independently-verified-terminal-signs) also exclude it. This proves **every** \(C_9\) candidate impossible, including repeated-parameter and affine-ratio rank losses.

## At most 135 actual pairs, not merely 135 diagonal values

For the remaining \(C_{22}\) factor, the primary \(H=\operatorname{Res}_s(C_{22},J)\) has the complete degree \(22\cdot21+12\cdot44=990\) at both places, hence in characteristic zero. Also use the true fixed parents
\[
 R=\operatorname{Res}_s(C_{22},Z),\qquad
 L=\operatorname{Res}_s(C_{22},\operatorname{Res}_z(m_{012},m_{013})).
\]
The regular raw minors in the last expression have \(z\)-degrees 3 and 4, and their \(s\)-degrees are both 23; the outer bound for the inner determinant is fixed at 161. The 122 and 161 bounds are padded by powers of the leading \(s\)-coefficient of \(C_{22}\), which has degree 12 at the base places. The univariate joint gcd degrees for \((H)\), \((H,R)\), \((H,R,L)\) are **990, 237, 135** independently at the two places. The characteristic-zero joint gcd has degree at most 135: use the multiplication maps of \(R,L\) in the 990-dimensional algebra \(K[g]/(H)\); its basis and reductions specialize because the leading coefficient of \(H\) is a base-place unit. Matrix ranks cannot rise under reduction, so the dimension of the joint quotient in characteristic zero is no larger than in the residue field. No unknown tableau is assumed to reduce and no reduced zero of a physical unit is called an exclusion. The full \(G_0\) is also coprime to this joint degree-135 part. Since \(G_0\) retains all twelve degrees, the same quotient-rank test with \(G_0\) added to the parents is a unit test in characteristic zero. Thus the four rigorously isolated real diagonal intervals \((146,147)/1000,(165,166)/1000,(197,198)/1000,(2335,2336)/1000\) each contain one root of \(G_0\) which is forbidden on the *entire* chart. Other real numbers in these intervals are not excluded by this statement.

To see that the multiplicity bounds the **number of pairs together**, fix a characteristic-zero diagonal \(g_*\), with \(n\) distinct actual fourth clocks. The two original clock cuts have no common vertical component, so \(C_{22}(g_*,s)\) and \(J(g_*,s)\) cannot both vanish identically. Thus \(n\le21\) even if the first polynomial vanishes entirely. Each of the three fixed Sylvester matrices for \(H,R,L\) has at least 33 columns. At \(g_*\), the ascending/descending monomial evaluation vectors for the \(n\) distinct fourth values are linearly independent by Vandermonde, and each lies in the kernel, since the two input polynomials vanish there. Hence each fixed determinant is divisible by \((g-g_*)^n\): the determinant of a regular polynomial matrix has order at least the corank of its specialization (constant invertible basis changes expose that many zero rows). This includes every leading-degree loss and requires no transversality. Summing over \(g_*\) gives the pair bound. The [no-free-ratio, unique shape, monic ordinary clocks, and chronological matrix rigidity](../sdirk-eight-silent-eighth-entire-star-finite/README.md#no-clock-pair-carries-a-full-terminal-ratio-line) leave at most \(135\cdot4\cdot2=1080\) full tableaux per chosen real \((t,u)\). Whether any candidate on the remaining component gives a real tableau is unresolved.

With python-flint 0.9.0, run `python3 monic.py` and `python3 direct.py`. The first accepts `--graph PATH` and `--vectors`; see [exact replay](exact-replay.txt). The [independent second replay](independent-replay.txt) reconstructs the six inputs from 52 diagonals × 50 physical fourth clocks, using the cubic Hilbert inverse rather than a Legendre kernel, then independently reproduces the complete 1783 coprimality fingerprints and the multiplicity census. The [portable Lean receipts](../../lean/RKCert/ReviewedNative/SDIRK8StarMonicNodalComponent.lean) verify the Hilbert inverse and both full finite Bézout identities at 1129 on [four stock compilers](portable-replay.txt). The characteristic-zero factors, rank multiplicity, and global physical proof are source-level rather than an end-to-end native RK theorem.
