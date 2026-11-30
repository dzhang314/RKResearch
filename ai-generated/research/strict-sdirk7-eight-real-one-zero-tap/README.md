# Both near-edge taps must be live in an eight-stage strict SDIRK7 method

Over characteristic-zero fields, any eight-stage strict SDIRK tableau of ordinary order at least seven must have **both** the actual front \(B_{32}\) and rear weighted-transpose near-edge tap nonzero. Here \(B=A/\gamma\) with one nonzero common diagonal \(\gamma\). In particular every real candidate is now all-active, with exactly two negative weights, at least five distinct live labels, and an arithmetic first/last three-clock progression in the two chronological directions. This is a restricted reduction of the remaining all-active problem, not a new unconditional real stage floor.

Use the conventions and actual \(Q,P,T,L,M,S_j\) crossing equations of the [visible-ghost proof](../strict-sdirk7-eight-real-visible-ghost/README.md). The [completed ghost exclusion](../strict-sdirk7-eight-real-singular-ghosts/README.md) lets us take all eight weights nonzero. Then \(D_b g\ne0\), and the visible-ghost proof gives \(g_8\ne0,\ \kappa(u)\kappa(v)\ne0\), and
\[
 bR=-D_b g/g_8,\qquad R=CB-BC-B^2.
\]
The [both-zero obstruction](../strict-sdirk7-eight-stage-face/README.md#5-separate-characteristic-zero-consequences) excludes Z/Z. It suffices to exclude **front Z, rear A**. The [balanced all-active weighted-transpose order transfer](../causal-profile-reduction/fixed-reflection-ranks.md) gives the other orientation: transpose in the nondegenerate signed weight form, reverse physical order and reflect the clock. It preserves ordinary order seven and the nonzero common diagonal. No assertion of reverse ordinary order on a tableau with ghosts is used.

## 1. Fixed spectral data and one true rear fourth read

In front Z the physical first three clocks are \(1,1+u,3-u\) and the seed is \(1,\kappa(u),\kappa(u)\), with \(u\notin\{0,1,2\}\). Write \(s=(1+u)(3-u)\), so \(\kappa(u)=s-2\) and the two variable clocks are the roots of \(P_s(X)=X^2-4X+s\). The front profile is \(H=1-2X+X^2/2\), independent of \(s\). Thus the degree-78 causal projection from the [front-Z singular certificate](../strict-sdirk7-eight-real-singular-ghosts/README.md#2-rear-z-rear-ghost-and-the-actual-quartic-fibers) is unchanged, even though \(s\) is now unconstrained by the output mask. It has the three quartic projections with exact joint \(v=2,1,0\), and one degree-30 projection, apart from the forbidden \(z=0\). The \(v=0\) component is itself forbidden; in the \(v=2,1\) components \(T\ne0\) and \(x_5=x_8,x_7\), respectively. The earlier exact \(v\)-gcd and these center reads depend only on \(Q,P\), not on any weight mask.

At the rear, let \(K=H_{\rm A}(v;Y)\), \(G=(J-I)K\) and \(Y=z-X\). Since \(K(1)=d(v)/2\ne0\), let
\[
 \ell(1)=-G(1),\qquad \ell(1+v)=-G(1+v)/\kappa(v)
\]
define an affine polynomial \(\ell\). The exact rear last-three normalized seed reads are \(g_i/g_8=K(z-x_i)/K(1)\) for \(i=6,7,8\). The actual cleared rear row advanced by \(N\) has reflected model \(G\); subtracting \(bG(z-C)\) annihilates \(E_3\) by the word grade \(3+3=6\). The annihilator is spanned by \(bR,(bR)C\) since \(\kappa(v)\ne0\), so the difference is \(b_i\ell(z-x_i)g_i/g_8\) in each coordinate, identified by its original last two values. The advanced row clears four, hence its fifth physical entry is zero:
\[
 \ell(z-x_5)g_5/g_8+G(z-x_5)=0. \tag{1}
\]
Also \(\delta(Y)=G(Y)+\ell(Y)K(Y)/K(1)\) has all three roots \(1,1+v,1+2v\). The last assertion is an explicit scalar rear phase identity, checked by clearing \(K(1)\kappa(v)\) in the replay. It can be used for any joint spectral candidate before any actual tableau is constructed.

Where used below, the degree-30 certificate earns \(T\ne0\) and distinctness of the six fixed raw sites \(1,a,b,x_6,x_7,x_8\), where \(a=zL/T,\ b=zM/T\) are the middle clocks (here \(b\) without an index in a polynomial read denotes the clock \(x_5\)). Further singular denominators will be stated with their own checks.

## 2. Eight distinct clocks on the degree-30 factor

Write \(F_6(X)\) for the product through the six fixed sites, and \(D(X)=F_6(X)P_s(X)\). At each physical site \(x_i\), its uniform cardinal numerator is the degree-seven read \(W_i=\mathcal I_z(D(X)/(X-x_i))\), using the uniform formula formally through degree seven. Ordinary order only pays degree six, so the actual quadrature is exactly
\[
 b_iD'(x_i)=W_i+\lambda
\]
for one free \(\lambda\) (the discrepancy in the seventh moment). The six fixed \(W_i\) are affine in \(s\). At either variable head clock \(X\), the other variable clock is \(4-X\), so \(W(X)=c_0+c_1X\) there, where
\[
 c_0=\mathcal I_z(F_6(X)(X-4)),\quad c_1=\mathcal I_z(F_6(X)).
\]
The five paid first-seed moments of \(D_b g\) give a quadratic numerator \(p\) with \(b_i g_iD'(x_i)=p(x_i)\). This follows from the Vandermonde nullspace by Lagrange leading coefficients. Its first three coordinates give the cleared polynomial
\[
\begin{split}
 p_F(X)={}&(s-3)(s-2)(c_0+c_1X+\lambda)\\
 &+\big[W_1+\lambda-(s-2)(c_0+c_1+\lambda)\big]P_s(X).
\end{split}
\]
Indeed \(P_s(1)=s-3\) and \(p_F=(s-3)p\). Independently let \(p_R(X)\) be the polynomial of degree at most two interpolating the last three values
\[
 (W_i+\lambda)K(z-x_i)/K(1),\qquad i=6,7,8 .
\]
The actual relationship is \(p_F=(s-3)g_8p_R\). Write \(p_R=p_{R0}+\lambda p_{R1}\), where \(p_{R1}\) is independent of \(s\). At clock \(b=x_5\), equation (1) gives
\[
 A_R\lambda+B_R(s)=0,\qquad
 A_R=\ell(z-b)p_{R1}(b)+G(z-b),\quad
 B_R(s)=\ell(z-b)p_{R0}(b)+G(z-b)W_5 .
\]
The degree-30 certificate checks \(A_R\ne0\); thus \(\lambda=-B_R(s)/A_R\) is affine in \(s\). The coefficients of \(p_F\) then have degree at most two in \(s\) (the apparent cubic terms of its constant \(X\)-coefficient cancel). Those of \(p_R\) are affine. The three exterior \(2\times2\) coefficient minors must vanish and have degree at most three in \(s\).

### Exact removal of two spurious roots

Both nonphysical slices \(s=2,3\) are roots of each of these cubic minors on **every** joint degree-30 spectral fiber. At \(s=3\), \(\kappa(u)=1\) and \(P_3(X)=(X-1)(X-3)\); then \(W_1=c_0+c_1\) as a formal cardinal numerator, so \(p_F=0\). This does not use a table of roots.

At \(s=2\), take instead the formal pair of roots \(2\pm\sqrt2\). There are eight distinct clocks with this pair: the exact fixed-six check below gives six distinct fixed clocks, and the synthetic last-seven distinctness is the already earned degree-30 coefficient guard of the [front-Z singular packet](../strict-sdirk7-eight-real-singular-ghosts/README.md#4-exact-specialization-including-the-nonsingular-guards), applied to the same \(z,v\) root and adjoining either root of \(\kappa(u)\) if necessary. The eighth site \(1\) is not one of the pair roots. No actual ghost tableau is assumed for this formal operation.

Set \(\lambda_0=-W_1(2)\), giving a synthetic scalar quadrature rule \(b^0\) exact through degree six with \(b_1^0=0\). We show that it satisfies the **linear scalar rear equation** \(A_R\lambda_0+B_R(2)=0\). Set \(h(X)=(X-a)H(X)\). The two actual crossing identities, now regarded just as scalar identities on the spectral fiber, are
\[
 \mathcal I_z[h(X)G(z-X)]=0,\qquad
 \mathcal I_z[h(X)(X-b)K(z-X)]=0 .
\]
Define \(m_6,m_7,m_8=b_i^0 K(z-x_i)/K(1)\). Complete them with \(m_1=0\), unknown \(m_2,\ldots,m_5\), to five zero moments through degree four. This is possible: the first four unknown sites \(2,\ldots,5\) are distinct, and the unique consistency test on their quartic product is the second crossing identity, by degree-six exactness. The \(h\)-moment then requires
\(m_5h(b)=-\sum_{i=6}^8 b_i^0 h(x_i)K(z-x_i)/K(1)\).
On the other hand, the two crossing identities and the affinity of \(\ell\) give
\[
 \mathcal I_z[h(X)\delta(z-X)]
 =\ell(z-b)\mathcal I_z[h(X)K(z-X)]/K(1).
\]
The left side under the synthetic quadrature consists only of the fifth term, because \(h\) vanishes at \(2,3,4\), \(\delta\) at \(6,7,8\), and \(b_1^0=0\). Since \(h(b)\ell(z-b)\ne0\) (distinctness and the modular rear-\(\ell\) guard), it follows that \(m_5=-b_5^0G(z-b)/\ell(z-b)\). The quadratic numerator for \(m\) now coincides with \(p_R\) at \(\lambda_0\) by the three rear values, so \(\lambda_0\) satisfies the claimed rear linear equation. Its unique solution is \(\lambda(2)=\lambda_0\), and \(p_F=0\) at \(s=2\).

Thus on every actual degree-30 spectral evaluation the three coefficient minors are divisible by the monic product \((s-2)(s-3)\). Neither factor can vanish on the genuine chart: \(s=2\) would kill \(\kappa(u)\), and \(s=3\) would clone clock \(1\) in the literal front Z. Monic polynomial division is performed **before** modular reduction, and the quotients have degree at most one whether or not a leading coefficient happens to vanish. At \(p=23\) the one degree-30 residue component with its unique joint \(v\) has all three pairwise \(2\times2\) determinants of these linear quotient coefficient rows nonzero (and the remainders zero). Thus the exact quotients have no common root in this chart. The lift is explained in Section 4.

## 3. Repeated labels are not removed by that division

First consider degree 30. Its six fixed sites are distinct. If both variable clocks hit fixed labels, their degree-six fixed nodal product has to integrate to zero. Its uniform mean is nonzero in every residue component at \(p=13\). If exactly one variable clock hits a fixed site \(t\), the other one is \(4-t\); the five possible fixed \(t\ne1\) are all tested. In each such physical mask there are seven distinct labels, so grouped weights are uniquely determined by degree six. The grouped weighted-seed mass has an affine numerator with the seven-site nodal derivative. At any singleton rear stage it is proportional to its normalized seed times the grouped uniform cardinal numerator. There are three available singleton rear stages: take \(6,7,8\) when the hit is at \(4\) or \(5\); otherwise take the other two and stage 5 using (1). The required collinearity of the three affine numerator values is an explicit scalar \(3\times3\) determinant. At \(p=13\) all five such determinants and the double-hit moment are nonzero in each of the degree \(6,12,12\) fields. The same calculation earns \(\ell(z-b)\ne0\) and the companion label distinctness on each single-hit mask. No arbitrary split of a grouped mass is asserted.

For either quartic with \(v=2,1\), \(x_5\) repeats \(x_8,x_7\), respectively; the other fixed labels are distinct (five in all). Without a further hit there are exactly seven labels. Let \(F_5(X)\) be the fixed nodal quintic. The variable-clock cardinal numerator is \(c_0+c_1X\) with the same formula using \(F_5\), now degree-six exact and with **no** free \(\lambda\). The grouped seed numerator (affine) must be \((s-2)(c_0+c_1X)\), fixed by the two distinct variable sites. Its requirements at \(x_1=1\), at the singleton \(a=x_4\), and across the two surviving singleton sites from \(6,7,8\), respectively, are three scalar affine equations in \(s\). At row \(a\), the physical advance \(N^3{\bf1}\) vanishes; its scalar model \(F=(J-I)H\) has discrepancy in \(F_3=\langle g,Cg\rangle\). Interpolation at the first three sites gives the affine discrepancy \([1-5s/6+(s+2)X/6]g/(s-2)\). In particular at \(a\) the necessary equation used here is
\[
 [1-5s/6+(s+2)a/6](c_0+c_1a)+F(a)W_4=0 .
\]
The first requirement is \(W_1-(s-2)(c_0+c_1)=0\). The last equates ratios fraction-free between the two genuine singleton rear seed numerators. All three pairwise augmented \(2\times2\) minors are nonzero modulo 13 for each quartic. If there is an additional hit at one of the four permissible fixed labels \(t\ne1\), the scalar polynomial \(F_5(X)(X-(4-t))\) of degree six vanishes on every label even if the companion also hits. Its moment is nonzero in each of the four tests for each quartic.

## 4. Exact arithmetic transfer and replay

The two quartic fields are already exact from the earlier \(v\)-gcd. On the degree-30 factor \(f(z)\), work over \(O=\mathbb Z_{(p)}\) for each selected prime. Its full degree is preserved, and one proper exact \(v\)-equation reduced modulo \(f\) has leading coefficient that is a unit modulo \(p\) in every \(z\)-component. Normalize it to monic, then take the finite free \(O\)-algebra on \(z,v\); the second \(v\) equation selects joint fibers. The computation verifies all residue factors, all full-degree leading tests and unique common linear \(v\) conditions. For each required nonzero denominator/obstruction, the finite test checks nonvanishing at every joint residue point (clear any listed denominators). As in the four-clock proof, together with the second \(v\) equation the tested element therefore generates the unit ideal modulo \(p\). A full-size multiplication matrix minor is a unit at \(p\); hence the ideal is the whole rational algebra as well. This also justifies the nonsingular clock and rear conditions before using the formulas. The short residual polynomials in \(s\) are affine, so their \(2\times2\) determinants are necessary regardless of their individual leading coefficients, with no univariate degree projection for \(s\).

Run `python3 -B check-one-zero.py` with Python 3 and SymPy, keeping the adjacent visible-ghost, four-clock and singular-ghost packets available. It checks the scalar rear identities, both exact quartic collision loci, all repeated-label residues and the divided-wedge affine minors. The adjacent Lean source proves the fraction-free front remainder and monic cubic division identity in a commutative ring. The physical and characteristic-zero bridge above is a mathematical proof, not a full native HasOrder wrapper.

