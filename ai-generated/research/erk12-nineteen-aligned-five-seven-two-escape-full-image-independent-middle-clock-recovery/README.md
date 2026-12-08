# Extra middle-clock constraints and finite clock recovery for the independent fifth head

**Theorem.** Retain the full-image independent fifth-head endpoint-marker chart of the [general inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md). Each first-seven inlet is fresh or has the genuine seventh repeat described there. In each direction there are now **two independent middle clock-mark relations** within the four-dimensional grade-five zero-inlet space. In the nonsingular \(G_0,G_A\) case these yield two additional homogeneous necessary equations, of bidegrees \((1,3)\) and \((3,1)\), augmenting the six bilinear one-hidden-stage equations.

In the additional branch where all numerical \(g\)-pools vanish and the square coefficient is nonzero, these same paid middle-clock pairings give an exact finite recovery of all new active middle clock labels, conditional on the two inlet parameter choices. There is then at most one possible remaining silent clock for each finite choice of new active labels.

These are scoped structural reductions, not an exclusion of the independent-marker branch. The unrestricted ERK12 real interval remains **19--20**. Written exact original-coordinate and algebraic proof, no native Lean.

## 1. A second genuine clock relation in each inlet

The actual endpoint contrast \(e=e_{19}-e_1\) belongs to both genuine grade-five numerical spaces. Its scalar model in physical coordinates is \(D_5\): for the original direction use \(e=D_5(c)-m\), and for the reflected direction use \(D_5(1-X)=-D_5(X)\) and the opposite literal endpoint contrast. The actual quadratic \(d\) is supported only on the two fixed physical indices 2 and 18, with common nonzero amplitude \(d_2\) and clock \(\theta\).

Let \(H_f(X)\) be the monic hull of the distinct **nondirty nonendpoint** numerical clocks of the forward first-seven inlet. It has degree four in the fresh case (the clocks \(t,p,tz,ty\)) or degree three in the genuine repeat case (the clocks \(t,p,tz\)). In either case \(H_f(0)\ne0\). The actual grade-five column
\[
u_H=H_f(c)+H_f(0)e-\frac{H_f(\theta)}{d_2}d
\]
vanishes on all first seven stages: at the origin the endpoint correction cancels \(H_f(0)\), at the quadratic peer its own compensation does so, and at every other inlet stage the hull vanishes. Its scalar model is \(H_f+H_f(0)D_5\). On the five middle stages it simply equals \(H_f(c)\). Likewise the true grade-five column
\[
u_{H,C}=C H_f(c)-\frac{\theta H_f(\theta)}{d_2}d
\]
vanishes on the first seven and equals \(C_M u_H|_M\) in the middle. Both have grade at most five because \(\deg H_f\le4\). Thus their middle clock relation is exact even though the corresponding *full* columns need not be related by clock marking (the literal endpoint correction is absent in the middle).

This supplements the genuine grade-four seed \(u_0\), which is the compensated \(K_1\) in the fresh case or the compensated degree-four scalar hull in the repeat case. Its clock mark \(C u_0\) is also grade five and prefix-zero. The two input seeds \(u_0,u_H\) are independent in that four-dimensional zero-inlet space: the former has nonzero scalar model of degree four, and the latter has degree five with leading coefficient \(132 H_f(0)\ne0\). The injective model map of that space makes this independence actual.

For the reflected suffix, let \(H_r\) be the physical monic nondirty nonendpoint hull of that first-seven reflected inlet, again of degree at most four, with \(H_r(1)\ne0\). Its extra seed is
\[
v_H=H_r(c)-H_r(1)e-\frac{H_r(\theta)}{d_2}d .
\]
It is a genuine grade-five suffix-zero column and equals \(H_r(c)\) in the middle. The grade-five suffix-zero column
\[
v_{H,C}=v_H+(C-I)H_r(c)
             -\frac{(\theta-1)H_r(\theta)}{d_2}d
\]
equals \(C_M v_H|_M\) in the middle: the added scalar factor vanishes at the reflected literal origin. The same degree argument makes \(v_H\) independent of the grade-four reflected seed.

Thus there are two independent input seed coordinates \(x_1,x_2\in\mathbb R^4\) and two corresponding output dual seed rows \(\ell_1,\ell_2\) determined solely by the inlet model spaces, with exact middle clock relations. This argument does not suppose that all middle clocks are distinct.

## 2. Two more homogeneous equations in the hidden couplings

Use the nonsingular pairing setup of the general compression theorem. In the basis of the four input columns and their hidden complement the actual middle blocks have upper-left matrices \(T,S\) and nilpotent couplings \(\mathbf a,\mathbf b\). The first two extension identities from the grade-four seeds impose the original linear restrictions on those couplings. The two independent clock-mark input identities of §1 force the bottom-left clock coupling row to annihilate both \(x_i\). The output identities force the upper-right clock coupling column to be annihilated by both \(\ell_i\); this follows by symmetry of the diagonal \(B_M\)-pairing since \(C_M\) is diagonal.

Recall the fixed Hankel \(K\), cyclic matrices \(H,L\) with \(H^{-1}=K^{-1}L\), and the fixed flag algebra for \(A_*\) in the general theorem. Let
\[
X_*=K^{-1}L S H.
\]
It is bilinear in the original hidden couplings. The six earlier homogeneous equations assert the nilpotent moment proportions and membership of \(X_*\) in the image of the flag-algebra projection.

Choose a fixed linear section of that projection onto its image, and let \(C_0(X_*)\) be the corresponding flag-preserving representative. This exists by the exact rank-thirteen proof, using only a fixed nonzero minor for its construction; it can be extended linearly to all \(4\times4\) matrices if desired. Its upper-right column \(c_0\) and bottom-left row \(d_0\) are bilinear in \(\mathbf a,\mathbf b\).

Every actual transformed clock matrix with top-left block \(X_*\) differs from this representative by a linear combination of the two fixed kernel maps of the general theorem. The projection onto the hidden first cyclic vector has zero upper-right column and a fixed bottom-left row \(d_1\). The map \(q_4e_5^{\mathsf T}\) has zero bottom-left row and fixed upper-right column \(c_1\). Thus the actual bottom-left row is \(d_0+r d_1\) for some scalar \(r\), and the top-right column is \(c_0+s c_1\) for some scalar \(s\).

Write \(z_i=K^{-1}L x_i\) (linear in \(\mathbf b\)) and \(w_i=\ell_i H\) (linear in \(\mathbf a\)). These are the input/output seed coordinates after the cyclic change of the four top coordinates. The actual input clock relations give \((d_0+r d_1)z_i=0\), and the output relations give \(w_i(c_0+s c_1)=0\), for \(i=1,2\). Eliminating the two scalar kernel coefficients without dividing yields the necessary equations
\[
\begin{aligned}
(d_0z_1)(d_1z_2)-(d_0z_2)(d_1z_1)&=0,\\
(w_1c_0)(w_2c_1)-(w_2c_0)(w_1c_1)&=0.
\end{aligned}
\]
The first has bidegree \((1,3)\) in \((\mathbf a,\mathbf b)\), and the second \((3,1)\). These are homogeneous even after changing to their allowed three-dimensional coupling coordinates. The equations remain necessary if any of the kernel reads vanish, since no division or asserted converse was used. They may be added to the earlier six equations in the exact bihomogeneous coefficient matrix of the compression theorem.

This strengthens the nonsingular middle gate for the independent marker in every fresh/repeat orientation. It does not by itself exclude all its continuously varying inlet parameters.

## 3. A repeated middle clock is a root of a known pencil polynomial

This observation requires just the actual paid middle pairing and \(G_0\) nonsingular, not \(G_A\) nonsingular. For any actual numerical clock \(\xi\) occurring at least twice among the five middle stages, the diagonal matrix \(C_M-\xi I\) has rank at most three. Hence by
\[
G_C-\xi G_0=V^{\mathsf T}B_M(C_M-\xi I)U
\]
the determinant \(\det(G_C-\xi G_0)\) is zero. The polynomial
\[
\Xi(X)=\det(G_C-XG_0)
\]
has degree exactly four since \(G_0\) is nonsingular. It is fixed once the two inlet model spaces are specified. A still higher clock multiplicity would force a correspondingly lower pencil rank. No order of the numerical clock values is assumed.

## 4. Zero pooled third adjoint: the whole clock inventory becomes finite after fixing the inlets

Retain the additional branch of the [endpoint-head census](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-head-census/README.md) in which the square coefficient is nonzero and every numerical \(g\)-pool vanishes. There are exactly seven distinct active labels, each with two distinct nonzero \(v\)-peers, plus precisely one other nondirty nonendpoint site with \(v=0\) at the sole affine root \(\eta\). Those eight numerical labels are distinct and none is a fixed interior root. There are fourteen active physical positions, two quadratic positions, and two literal endpoints.

By the actual first-seven fresh/repeat theorem, each end consumes exactly five active positions: stage three in its own orientation, its paired stages four and five, and both stages six and seven. In the fresh case its active labels there consist of one already completed pair and three singleton labels. In the repeat case there are two completed pairs (including the actual sixth/seventh repeat) and one singleton label. The repeated seventh peer is nonzero in this branch because its clock also has a nonzero peer and there are exactly two nonzero peers at every active label.

Completed pairs at either end cannot have any other peer anywhere, by the exact two-peer census. Thus numerical overlaps between the two ends can only pair singleton labels, and each singleton list is internally distinct. Let \(s\) be the total number of these early singleton positions counted in both ends, namely 6, 4 or 2 according as both, one or neither end is fresh. Let \(l\) be the number of cross-end matches of singleton labels. Every unmatched singleton must acquire its second nonzero peer in the middle. Of the five middle positions four are active (the sole silent nonendpoint site is necessarily middle). The other active middle positions therefore form new complete pairs. The exact number \(n\) of such new labels is
\[
n=\frac{4-(s-2l)}2=2-s/2+l .
\]
In particular both-fresh requires at least one cross-end match; the possibilities for \(n\) are:
\[
\begin{array}{c|c|c}
\text{fresh ends}&l&n\\\hline
2&1,2,3&0,1,2\\
1&0,1&0,1\\
0&0,1&1,2
\end{array}
\]
Each new label has two physical peers in the middle, so each is a root of the fixed quartic \(\Xi\) of §3 whenever \(G_0\) is nonsingular. Thus for fixed inlet parameters there are finitely many possibilities for **all seven active labels**: the union of the two early active inventories, with those \(n\) additional roots of \(\Xi\). They must satisfy the original nonfixed and distinct-label guards. This covers cross-end matches without assuming numerical order or incorrectly treating the occurrences as separate labels.

For any one such finite choice, let \(H_7\) be the monic hull of the seven distinct active labels. The entire remaining clock is determined by the exact Cauchy identity of the prior census. Indeed its eight-label hull is \(H_8=(X-\eta)H_7\); at each fixed interior root \(\xi\) the fixed-weight residue identity is
\[
K_\xi(\xi-\eta)=-\nu,\qquad
K_\xi=\omega(\xi) D_5'(\xi) H_7(\xi)\ne0 .
\]
Consequently the five \(K_\xi\) are pairwise distinct: equality at two distinct roots would force \(K_\xi(\xi_1-\xi_2)=0\), impossible. For any two of them the only possible silent clock is
\[
\eta=\frac{\xi_1K_{\xi_1}-\xi_2 K_{\xi_2}}{K_{\xi_1}-K_{\xi_2}}.
\]
All remaining three residue equations must then hold exactly, and \(\eta\) must avoid the fixed and active roots. No additional unknown middle clock remains in this census after specifying the two inlet choices and a finite root subset of \(\Xi\). The original tableau coefficients and actual causal constraints are of course not determined by this necessary clock inventory.

This finishes the stated finite recovery and the extra middle-block equations. The singular \(G_0\) or once-advanced pairing cases, the continuously variable inlet parameters, and other independent-marker pool branches remain separate.
