# All remaining zero-weight eight-stage strict SDIRK7 charts are impossible

**Result.** Any strict eight-stage SDIRK tableau of ordinary order at least seven, with nonzero common diagonal, has all eight weights nonzero. This holds over characteristic-zero fields, hence over the reals without any sign or stage clock assumptions. For ordered fields the [existing sign count](../strict-sdirk7-eight-stage-signs/README.md) then makes exactly two of those weights negative. The all-active real problem is not resolved here; the unrestricted real minimum remains in \([8,9]\).

## 1. What is left after the earlier packets

The [visible-quadratic result](../strict-sdirk7-eight-real-visible-ghost/README.md) forces \(b_1=0\) and hides \(g=2Bx-x^2\) whenever there is a zero weight. The [four-clock proof](../strict-sdirk7-eight-real-four-clocks/README.md) forces at least five distinct active labels, so excludes four or more zero weights. The paid rank inequality \(m\le 2\dim(F_3\cap\ker D_b)\) forces a fully hidden cubic plane if \(m=3\), where \(m\) counts zero weights. With the five-label condition this is clock-invariant. A fully hidden \(F_3\) with exactly two ghosts is also clock-invariant, being the coordinate plane on the first two rows. Both are excluded by the [clock-stable hidden plane argument](../strict-sdirk7-eight-real-hidden-head/README.md#4-a-clock-stable-hidden-cubic-plane-is-also-impossible).

Thus the actual remaining case has one or two ghosts, \(D_b g=0\), and \(D_b Ng\ne0\). The exact head identity \((C-I)g=\kappa(u)Ng\) forces \(\kappa(u)=0\). Notation is as in the preceding proofs: \(B=A/\gamma,\ x=B{\bf1},\ z=1/\gamma,\ C=\mathrm{diag}(x),\ N=B-I\), \(x_2=1+u\), and \(\kappa(s)=1+2s-s^2\). Use one-based indices. The cubic defect \(\phi=Ng\) has literal values
\[
 \phi_2=u,\quad
 \phi_3=
 \begin{cases}
 2-u & \text{front Z},\\
 (u+2)/2 & \text{front A}.
 \end{cases}
\]
In Z there is only the first tap. In A, \(\kappa(u)=0\) gives \(d(u)=4u\), so \(d(u)B_{32}=2u(3u-2)\) fixes that tap and \(\phi_3=2u-B_{32}\). No conclusion about the unknown signs or order of clock values is needed.

## 2. Rear Z, rear ghost, and the actual quartic fibers

Use the exact physical crossing profiles and \(Q=P=0\) of the visible-ghost proof, including its scaled \(T,L,M\) identities. At rear G use the [actual terminal-ghost phase](../strict-sdirk7-eight-real-hidden-head/README.md#2-exact-rear-branch-when-weight-six-is-zero), with \(j(v)=v^3-4v^2-v+2=0\) and \(K_{\rm G}(Y)=(Y-1)(Y-1-v)\). For each front phase, rear Z gives a degree-\((6,14)\) pair in \(z\) modulo \(\kappa(u)=0\); its full-degree reduction is coprime at both roots of \(\kappa\) modulo 17. Rear G has the same degrees over the rank-six coefficient algebra with \(\kappa(u)=j(v)=0\). Modulo 23 the \(u\) polynomial splits with two distinct roots, the \(v\) cubic is irreducible, and the pair is coprime in both cubic fields with full degrees preserved. Thus the Sylvester determinants are units in the residue coefficient algebras; their multiplication determinants are nonzero there on the respective finite bases, so the exact determinants are units after rational extension.

Now take rear A (\(b_6b_7b_8\ne0\)). For either front phase the \(v\)-resultant of \(Q,P\) in \(z\), over \(\mathbb Q[u]/(\kappa(u))\), has degree 78. Its complete factor degrees and multiplicities are \(z^{24}\), three quartics of respective multiplicity 1, 2 and 3, and a degree-30 factor of multiplicity 1. Only \(z=0\) is discarded without further test.

For each quartic, reduce both actual crossing equations over the corresponding irreducible characteristic-zero \(z\)-field. Their exact monic common \(v\) polynomial is respectively \(v-2,v-1,v\); this is a joint gcd, not overlapping projected root intervals. The \(v=0\) case is forbidden by the literal last two clocks. For \(v=2,1\), \(T\ne0\) in that field, so the middle clocks are \(x_4=zL/T,\ x_5=zM/T\). The seven physical coordinates \(2,\ldots,8\) have exactly six distinct clocks: the equal pair is \((5,8)\) for \(v=2\), \((5,7)\) for \(v=1\), in either front phase. Their monic six-clock product must have zero uniform mean, even if a further weight vanishes, because \(b_1=0\) and the degree-six quadrature is exact. The replay computes this mean in the exact \(z\)-field and shows it is nonzero in all four fibers. For example in front Z the two nonzero residues are
\[
 -29z^3/63+400z^2/63-132z/7+32/3,\qquad
 -499z^3/1260+38z^2/7-53z/3+86/7.
\]
All conjugates are covered by the field computation.

## 3. The paid square in the degree-30 fibers

This test uses a nonlinear ordinary payoff, not the scalar rear affinity (which in this branch repeats a crossing cut). The guards in the next section prove, for every surviving exact joint fiber, \(T\ne0\), \(\kappa(v)\ne0\), and all the denominator factors below nonzero, before using this calculation.

Put \(X_i=T x_i\) for \(i=2,\ldots,8\), so \(X_4=zL,\ X_5=zM\) by the paid middle relations. The other five are just the literal known clock values multiplied by \(T\). With distinct \(X_i\) define the cardinal data
\[
 D_i=\prod_{j\ne i}(X_i-X_j),\qquad
 W_i=\mathcal I_{zT}\left(\prod_{j\ne i}(X-X_j)\right).
\]
The degree-six quadrature and \(b_1=0\) force the actual \(b_i=W_i/D_i\). The guards prove all \(W_i\ne0\), so there is **only** the ghost at row one in this fiber (not presupposed).

Let \(R=CB-BC-B^2\) and \(r=bR\). Since \(g=e_1\) now, \(r_1=0\) by the paid pairing \(r g=0\). The five zero scalar moments of \(r\) on the seven remaining physical sites give
\[
 r_i=\frac{R_1(X_i)}{D_i}
\]
with \(R_1\) affine. To see this without assuming positivity, the Lagrange leading coefficient shows \(\sum_i X_i^j/D_i=0\) for \(0\le j\le5\). This produces two independent vectors \(1/D_i,X_i/D_i\) in the five-moment nullspace, which has dimension two. The genuine last two reflected reads \(r_7=-\kappa(v)b_7,\ r_8=-b_8\) fix the affine numerator. Define its fraction-free form
\[
 \widehat R_i=(X_8-X_i)(-\kappa(v)W_7)+(X_i-X_7)(-W_8),\qquad
 r_i=\frac{\widehat R_i}{(X_8-X_7)D_i}.
\]
In this same fiber \(\kappa(v)\ne0\) and \(r_7,r_8\ne0\) with distinct clocks. Thus \(r,rC\) span \(\mathrm{Ann}(E_3)\) (both paid, independent on the last two). The actual row \(D_b\phi\) also belongs to that annihilator by grade \(3+3=6\). It is therefore a linear polynomial in the scaled clock times \(r_i\); \(\widehat R_2\widehat R_3\ne0\) allows the two head values to fix it. Set
\[
 M_i=(X_3-X_i)W_2\phi_2\widehat R_3
      +(X_i-X_2)W_3\phi_3\widehat R_2 .
\]
Then
\[
 (D_b\phi)_i=\frac{\widehat R_iM_i}
 {D_i(X_3-X_2)\widehat R_2\widehat R_3}.
\]
The actual squared defect payment, also grade \(3+3=6\), is \(\sum_i b_i\phi_i^2=0\). Substitute and clear the earned nonzero factors to obtain the necessary polynomial
\[
 S=\sum_{i=2}^8 \widehat R_i^2 M_i^2
              \prod_{\substack{2\le j\le8\\j\ne i}}D_j W_j=0 .
\]
Here every \(W_i,D_i,X_i,\widehat R_i,M_i\) used to construct \(S\) is polynomial in the coefficient variables with only fixed rational denominators; no numerical inverse of a proposed physical tableau is used.

## 4. Exact specialization, including the nonsingular guards

As in the four-clock proof, for each degree-30 factor first fix the finite-free \(z\)-algebra over \(O[u]/(\kappa)\), with \(O=\mathbb Z_{(p)}\). Reduce the two \(v\)-equations modulo that exact factor. Take a nonzero one as first equation; its exact leading \(v\) coefficient is nonzero at **all** residue components, so is a unit in the finite \(z\)-algebra. Making it monic preserves a finite free \(O\)-algebra and loses no characteristic-zero evaluation. The other \(v\) equation selects the actual joint solutions.

For front Z choose \(p=23\), where each \(u\) root has one degree-30 \(z\) component. For front A choose \(p=31\), with \(z\) component degrees \(1,6,23\) at one root and \(3,12,15\) at the other. At each component the two \(v\) equations have a unique linear common factor. The check explicitly preserves the exact \(z\) and first \(v\) degrees, verifies the complete residue factorization and irreducibility, and evaluates both
\[
 \Gamma=T\,\kappa(v)\widehat R_2\widehat R_3\prod_{i=2}^8D_iW_i,\qquad S
\]
as nonzero at every resulting finite joint fiber. This includes guarding distinctness, visibility of all seven remaining weights, and both head interpolation pivots. To transfer rigorously, the second \(v\) equation and \(\Gamma\) generate the unit ideal of the finite algebra modulo \(p\), since they have no geometric common point there. Therefore the multiplication map by the two polynomials is surjective modulo \(p\), so a full-size minor is a unit at \(p\), and the ideal is the whole rational algebra too. This earns every exact guard, including excluding \(T=0\). The same argument for the second \(v\) equation and \(S\) contradicts the required square. There is no assumption that characteristic-zero roots or tableau entries can themselves be reduced modulo the chosen prime.

## Replay

Run `python3 -B check-singular.py` with Python 3 and SymPy, keeping the adjacent four-clock and visible-ghost packets present. It recomputes all exact quartic resultants, joint field gcds, collision equalities and nonzero nodal means, and the full-degree finite receipts for the large fibers. The adjacent portable Lean module checks the denominator-free head advance and the affine square interpolation identity, not the whole order contract. This packet plus its three predecessors exhausts every zero-weight mask, without addressing the all-active real chart.

