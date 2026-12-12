# The projective nineteen screen excludes all rational four-transitive nine-weight hulls

In the [rank-four mask chart with nine distinct weights](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md) of normalized real width-twenty DIRK14 and ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), write the proper ordinary hull as
\[
        H=J_8+\lambda J_7+\mu J_6+\nu J_5 .
\tag{1}
\]
The literal first raw is weighted at zero and the full ordinary hull is \(xH\). If \(\lambda,\mu,\nu\) are rational, the splitting-field group of the proper hull cannot be transitive on ordered four-tuples of distinct roots (in particular cannot be \(S_8\) or \(A_8\)). Neither bounded denominators nor good reduction of the full hull is assumed. The proof uses all affine and projective reductions at \(19\), with a first-order test at the single exceptional boundary point.

For algebraic parameters the same argument applies over \(K=\mathbb Q(\lambda,\mu,\nu)\) if there is a valuation of residue characteristic \(19\) with prime-field projective residue \([1:\lambda:\mu:\nu]\), and, at the pure \(J_5\) point, with the prime-field projective tangent residue specified in §2. Rational parameters automatically meet these valuation requirements. This is an arithmetic obstruction in a fixed real rank chart, not a stage bound over characteristic \(19\) or an unrestricted stage-count exclusion.

## 1. Affine residues and ordinary boundary residues

Use the [ordered-role valuation transport](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-residue-seventeen/README.md#1-why-a-single-residue-role-is-sufficient-even-at-repeated-reduction) and its [primitive homogeneous extension](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-projective-seventeen/README.md). At any place at \(19\), normalize the homogeneous degree-eight proper hull to integral coefficients with nonzero reduction. Its finite residue roots are reductions of integral actual roots; nonintegral actual roots produce factors at infinity. For any four selected distinct finite residue roots choose one actual lift of each, including when the full reduction has repeated roots. Extend the place to the splitting field of \(H\) and use the four-role action to arrange those ordered residue images for the actual first four proper debuts. This step does not require full splitting over the prime field or distinctness at omitted residue roots.

With \(\widetilde H\) the scaled proper hull, use
\[
                \widetilde v_r
                      \coloneqq\frac{r}{\mathcal J[x\,\widetilde H(x)/(x-r)](1)}
\tag{2}
\]
at the selected actual proper nodes. Here the quotient by \(x-r\) is taken first. Compared to the monic proper hull these \(v\)-values are scaled by a single nonzero constant, independent of role; the actual fourth determinant remains zero. The synthetic division is integral at selected integral roots and commutes with reduction, even when the leading degree drops or a residue root is repeated. Only the chosen four nonzero distinct roots, their unit Hermite differences, and their unit denominators in (2) enter the checked determinant.

The exact replay finds a nonzero fourth witness for each of the \(19^3=6859\) affine parameter reductions, and for each of the \(380\) projective boundary reductions of the form \(J_7+tJ_6+uJ_5\) or \(J_6+tJ_5\). It uses finite splitting extensions of \(\mathbb F_{19}\) and allows repeated full reductions and zero roots. The remaining boundary point is the pure \(J_5\) polynomial. At that point the zeroth-order fourth determinant cannot be used.

## 2. The pure \(J_5\) point and matched root lifts

At the pure \(J_5\) point, \(\nu\ne0\), and we can choose the normalized actual polynomial to be
\[
  \widetilde H=J_5+\epsilon J_6+\eta J_7+\zeta J_8,\qquad
  (\epsilon,\eta,\zeta)\coloneqq(\mu/\nu,\lambda/\nu,1/\nu).
\tag{3}
\]
All three ratios have positive valuation, with zero ratios allowed. Take \(\xi\) to be a nonzero one of least valuation, using the first in this displayed coordinate order in case of ties. The reductions of their quotients by \(\xi\) form a nonzero projective direction with first nonzero coordinate one. The additional hypothesis for general algebraic parameters is that this direction is over \(\mathbb F_{19}\). There are exactly \(381\) such directions.

The finite proper roots of the reduction are the five distinct nonzero roots of \(J_5\), checked at \(19\); the remaining three projective roots are at infinity. Choose an ordered residue role among those five as below, and transport the actual ordered role to it. Extend the resulting place further to include the roots of the **exact characteristic-zero** \(J_5\). For each selected root \(r\) of \(\widetilde H\) choose the \(J_5\) root \(r_0\) with the same residue \(\bar r_0\). Such a root exists because \(J_5\) has simple full reduction in the finite splitting field. The divided difference of \(J_5\) between \(r,r_0\) is a unit, reducing to \(J_5'(\bar r_0)\). By (3), \(r-r_0\in\xi\mathcal O\), and
\[
 \overline{(r-r_0)/\xi}
     =-\frac{\overline{\epsilon/\xi}\,J_6(\bar r_0)
                 +\overline{\eta/\xi}\,J_7(\bar r_0)
                 +\overline{\zeta/\xi}\,J_8(\bar r_0)}
                 {J_5'(\bar r_0)} .
\tag{4}
\]
Here \(\mathcal O\) is the extended valuation ring. The divided difference is interpreted polynomially, so this is also legitimate if \(r=r_0\). It uses neither a discreteness assumption on the value group nor a reduction of any actual RK coefficient.

## 3. Exact zeroth-order cancellation and the cubic leading test

On the exact \(J_5\) roots the boundary \(v_r\) from (2) is a common nonzero multiple of \(rJ_4(r)\). Indeed integrate the \(x\,dx\) Christoffel–Darboux kernel of degree four in its first variable: at a \(J_5\) root \(r\) only \(J_4(r)J_5(x)/(x-r)\) remains, giving that normalization. The following identity at a root of \(J_5\) is exact:
\[
                    \mathcal J[xJ_5](r)=-\frac6{77}rJ_4(r).
\tag{5}
\]
One way to compute it is \(xJ_5=(L_6+L_5)/2\), then integrate as \((L_7-L_5)/52+(L_6-L_4)/44\). At a \(J_5\) root use \(L_6=-L_5\) and the two adjacent Legendre recurrences; the result is (5). The replay also checks (5) by polynomial remainder over \(\mathbb Q\). Thus a common multiple of \(\mathcal J[xJ_5]\) gives the primitive of the fourth proof's \(\omega\) on any chosen first three \(J_5\) roots: it is zero at zero, its derivative vanishes at zero and all five roots, and its values match the required \(v_r\). The primitive degree is at most seven, with the Hermite data proving uniqueness. In particular
\[
                  W=\omega(e)=0,\qquad N=\mathcal J\omega(e)-v_e=0
\tag{6}
\]
at this exact base point, for every fourth role. This explains why the pure reduced determinant is insufficient.

For the transported actual roots and ratios in (3), use the same normalized \(v_r\) from (2). All rational evaluations giving \(W,N\) have unit denominators at the matched base roots for the checked roles: selected roots and all fixed differences are units, and the base \(\mathcal J[xQ_r](1)\) denominators are checked units. Synthetic division specializes coefficientwise. A first-order expansion modulo \(\xi^2\mathcal O\) is thus valid for every operation; for an inverse of a unit, use \((a+\xi b)^{-1}\equiv a^{-1}-\xi b a^{-2}\). Equation (6) is exact on the matched characteristic-zero base, so \(W,N\in\xi\mathcal O\) and their quotients reduce to the dual-number computations using (4). Reducing only a congruence \(W,N\equiv0\pmod {19}\) would not justify this step for arbitrarily small \(\xi\).

In the rank-four fourth proof the first linear form is homogeneous degree one in \(W,N\), and the second degree two:
\[
 U=N(\psi-e\phi)-W(\mathcal J\psi-e\mathcal J\phi),\qquad
 V=N[W(p_0+\mathcal J\phi)-N\phi]-W^2\mathcal Jp_0 .
\tag{7}
\]
All displayed scalars here are evaluated at the fourth clock. The scaled first-three heads and Hermite polynomials in their coefficients use integral fixed node differences and no forbidden pivot. Consequently the reduction of \(D_4/\xi^3\) is the coefficient determinant of (7) with the base node data and the first-order residues of \(W/\xi,N/\xi\). Higher terms in the nodes or coefficients cannot contribute to this first nonzero cubic degree. The determinant must be zero because the actual \(D_4=0\).

The independent dual-number replays check all \(381\) directions and choose, for each, one of the \(60\) roles with unordered first pair among the five finite roots. At that role the base third pivot and first-order \(W/\xi\) are nonzero, and the normalized cubic determinant is nonzero. Swapping the two first roles only swaps the initial heads, so one checked ordered representative suffices for Galois transport. This contradicts the reduced \(D_4/\xi^3\), and closes the pure \(J_5\) point. The original fourth determinant is cleared before this leading-term calculation; no division by a potentially nonintegral actual diagonal is used.

## Replay and scope

Both standard and direct modes agree on the \(6859\) affine, \(380\) non-pure boundary, and \(381\) tangent-direction witness digests. The adapter reuses the pinned affine engine in both ordinary census branches. The new tangent check uses finite dual numbers with the explicit root derivative (4); its two paths evaluate Hermite cardinal derivatives or construct the coefficient polynomials and compare the resulting normalized fourth forms. There is no enumeration of real parameters or inference from a residue tableau.

Since rational parameters give prime-field residues in both the projective and tangent steps, the asserted rational-hull obstruction follows. General algebraic parameters lacking such a place or direction, splitting groups without ordered four-tuple transitivity, repeated weights, and the unrestricted twenty-stage question are not decided by this theorem. This is a written argument with exact arithmetic, not Lean-native.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
