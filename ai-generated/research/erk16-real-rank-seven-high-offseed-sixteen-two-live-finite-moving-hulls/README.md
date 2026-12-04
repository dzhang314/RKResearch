# Finite hull pairs and higher-order causal filters for the early-ghost moving quartic

This note concerns only the [remaining real sixteen-seed two-live moving quartic](../erk16-real-rank-seven-high-offseed-sixteen-two-live-late-moving-residue/README.md). The original width is 26, order is 16, \(f_8=10\), the first reverse seed is zero, and \(\dim L_6=7\). There are sixteen physical quadratic seed sites, seven originally living offseed sites, and a seed-independent extra with opposite nonzero coefficients on exactly two original offseed sites \(p<r\) of equal clock \(\xi\). Their ordinary weights are not proportional to those coefficients. The original literal origin is living offseed, \(q=2\), the fifth trace is \(J\mathbb R[X]_{\le1}\) with \(J\) monic quartic and \(J(0)\ne0\), and the full literal silent carrier \(K\) is already in \(F_5\). The original fifth and sixth ordinary fits are invisible everywhere offseed, and the seventh fit is visible only at the pair. The first two nonzero effective living clocks contain \(\xi\).

Pooling the two original ordinary weights at the same clock gives six distinct effective living clocks. Write \(H\) for their hull. For the monic orthogonal polynomials \(K_i\) for \(X(1-X)\), the actual moving hull is
\[
                  G=JH/[X(X-1)]=K_8+\rho K_7+\sigma K_6 .
\]
The first-ghost cases have at most **294,000 complex hull pairs** \((\rho,\sigma)\) satisfying the two lowest necessary stops, and the second-ghost cases at most **78,400**. The slice \(\sigma=0\) is impossible in either case. The common root \(J,H\) case is excluded. The remaining candidates must pass the additional actual order-eight and order-nine filters below, including a genuine physical obstruction to an early second copy in the first-ghost case. These are hull parameters, not tableau counts or an enumeration of the intersections. Both ghost orders remain open. There is no new unrestricted stage bound.

## 1. Original stage data and the necessary left stops

Retain the earlier physical copy \(p\) for the effective order only. Write the effective nonzero, nonunit chronological portion as \(\xi,a,b,c\) if the ghost is first or \(a,\xi,b,c\) if second; \(a,b,c\) are singleton numerical groups. The effective living origin \(0\) is a singleton, and the literal unit terminal follows all these retained sites. This notation does not constrain numerical order or the later original position of \(r\).

Put \(I_j(t)=\int_0^t X^jJ\). For actual \(F_5\) lifts \(\mathbf w,\mathbf v\) of \(J,XJ\), the true sixth seed-zero difference \(\mathbf v-C\mathbf w\) belongs to \(K\), which is clock-invariant. Use \(\mathbf f=J(\mathbf c)-\mathbf w\) and exact errors \(\mathbf E_j=AC^j\mathbf f-I_j(\mathbf c)\). The genuine grade payments from the previous proof are \(E_1\) in \(F_6\), \(E_2\) in \(F_7\), \(E_3\) in \(F_8\), and \(E_4\) in \(F_9\). The silent part of \(\mathbf f\) contributes no \(A\)-read at an original living offseed receiver, in any mark, since it is in the full literal \(K\) and \(AK\) is quiet. The \(\mathbf f\) values on original seeds vanish. At each living receiver, for \(j\ge1\), only earlier **nonzero originally living offseed** clocks contribute to \(AC^j\mathbf f\); the earlier zero is masked. Copies that precede that receiver at \(\xi\) can be combined in this input calculation at their common numerical clock, without identifying their output errors.

* If the ghost is first, \(E_1(p)=0\) gives \(I_1(\xi)=0\). At the first singleton \(a\), the only earlier nonzero clock is \(\xi\). The genuine \(E_1,E_2\) are quiet there, so \(I_2(a)-\xi I_1(a)=0\).
* If the ghost is second, the first singleton \(a\) has no earlier nonzero clock. Its \(E_1,E_2\) are quiet, so \(I_1(a)=I_2(a)=0\).

Also \(F_3\subseteq K\): each genuine \(F_3\) vector and its first two clock marks lie in \(F_5\), and a nonzero polynomial in \(J\mathbb R[X]_{\le1}\) cannot retain that degree range after multiplication by \(X^2\). Thus its entire actual seed trace vanishes, by polynomial comparison on at least fifteen labels. In fact \(f_3=2\). If \(f_3=3\) it equals the rank-three original invariant \(K\), with the [original forward Hermite gain](../erk16-real-rank-seven-four-to-fourteen-labels-excluded/README.md#2-use-the-actual-seventh-grade-clock-marks-not-the-entire-seventh-space) of at least two into \(F_4\), above \(f_4\le4\). The literal original \(F_4=K\) conclusion at \(\tau=3\) remains the separate earlier proof; it is not assumed for \(\tau=4\).

## 2. Symmetric norms for the two lowest stops

On the eight roots of \(G\) counted with multiplicities, select the four roots of a monic \(J\) as a subset of indices. Define
\[
 U_J(x)=\frac{I_1(x)}{x^2},\qquad
 V_J(x)=\frac{I_2(x)}{x^3},\qquad
 W_J(x,y)=xV_J(x)-yU_J(x).
\]
These are polynomials in the selected and marked roots, after their indicated cancellations, and the normalizations are valid on an actual proper marked clock. Take symmetric products \(L,B,C\) respectively of \(U_J(x)\), \(V_J(x)\) and \(W_J(x,y)\), over every allowed selection and marked clock or ordered marked pair outside \(J\). They are polynomials in \(\rho,\sigma\) over the rationals, with denominators prime to 4001. These formulas include repeated auxiliary roots by index, so they do not presuppose a simple polynomial \(G\). An actual upper bound on the candidate hull set is obtained by allowing the two factors to vanish for different selections: first ghost requires \(L=C=0\), second ghost requires \(L=B=0\). The extra marked filters in Section 4 always require the same physical selection and order.

For a fixed complex \(\sigma\) and \(|\rho|\to\infty\), seven roots approach the simple roots of \(K_7\) (divide by \(\rho\) and take disjoint small circles). The remaining root divided by \(\rho\) tends to \(-1\) by the monic root sum. For \(L,B\), a large marked clock contributes degree at most four, and a large selected root contributes at most one; the counts are \(35\) and \(140\), giving bound \(280\) on the degree in \(\rho\). For \(C\), a large first mark contributes degree at most five, a large second mark at most one, and a large selected root at most one, with counts \(105,105,420\), giving bound \(1050\). In each product, **the coefficient of the full bounding power of \(\rho\) is independent of \(\sigma\)**: scale each individual factor by its own indicated maximal power of \(\rho\), and its limit is a polynomial in the limiting bounded roots and the normalized large root \(-1\). Unscaled bounded factors likewise have limits in those same \(K_7\) roots. The product of these limits is independent of the fixed \(\sigma\), even if some individual limit is zero. This limit is exactly the coefficient at the bound.

The same bounds hold for the **total** degrees in \((\rho,\sigma)\). On a generic complex line \((\rho,\sigma)=(v t,w t)\), the dominant polynomial is \(vK_7+wK_6\) with \(v\ne0\) and seven simple roots, which is an open choice since \(v=1,w=0\) works. The one-large-root argument bounds the power of \(t\) by the same counts. A higher total homogeneous term could not vanish on all such directions.

The finite replay restricts to \(\sigma=0\) at prime \(4001\). It builds \(K_8,K_7\) by exact rational orthogonality, then uses the finite splitting fields at 1,051 distinct square-free specializations of \(\rho\). After interpolation it verifies degrees \(280,280,1050\) for \(L,B,C\), respectively, and \(\gcd(L,B)=\gcd(L,C)=1\) on this residue slice. Thus the constant leading coefficients at the stated \(\rho\) bounds are nonzero and units at 4001. The true bivariate resultants \(\operatorname{Res}_\rho(L,B)\) and \(\operatorname{Res}_\rho(L,C)\) are nonzero polynomials in \(\sigma\): their specialization at \(\sigma=0\) and reduction at 4001 is the exact nonzero univariate resultant, with no drop in the two input \(\rho\) degrees. Therefore there is no common component involving \(\rho\). A vertical irreducible component would have to divide the coefficient of \(\rho^{280}\) in \(L\), which is a nonzero constant, so none exists. Bézout over the complex numbers gives bounds \(280\cdot280\) and \(280\cdot1050\) on hull pairs. Moreover the entire characteristic-zero \(\sigma=0\) slice is excluded by the same finite gcds: the first specialized polynomial has unit leading coefficient, so a common characteristic-zero monic factor would reduce to a nonconstant common factor. Both assertions concern parameters of \(G\), not the full tableau.

## 3. The actual effective clocks are not dormant, and one timing is impossible

Suppose \(J(x)=0\) at any effective living clock \(x\). Here \(x\ne0\) by assumption. In the true scalar rule for \(J\), that site's contribution is zero for every probe, including when it is the two-copy group. Omit the factor \(X-x\) from \(H\). The resulting \(JH/(X-x)\) is monic of degree nine and orthogonal through degree six, since the probe degree is \(5+6=11=q+9\) and vanishes on every still effective scalar site. It still has both endpoint factors: zero is retained in \(H/(X-x)\), and one is either retained there or supplied by \(J\) if \(x=1\). Positivity for \(X(1-X)\) makes the product the fixed simple nine-point Lobatto hull. The first physical nonzero living receiver \(t\) is proper (the literal terminal is the sole effective unit group), has the true \(F_6\) stop \(I_1(t)=0\), and is now one of the seven proper Lobatto roots **even when it is the removed site**. If \(x\ne1\), \(J\) is a product of four proper roots; if \(x=1\), \(J\) is a product of three proper roots and \(X-1\). The attached fixed replay checks every such \(J\) and every proper \(t\), whether or not \(t\) is a root of \(J\), on \(245,245\) instances at each of \(1033\) and \(100483\). All exact products are nonzero. Denominators are units and the proper roots split distinctly at those primes, so the vanishing is impossible in characteristic zero. This proves \(J,H\) are coprime. In particular the genuine scalar masses \(M_x=\int_0^1 JH/(X-x)\) are all nonzero: they are the actual nonzero effective ordinary weight times \(J(x)H'(x)\).

If the ghost is first and the later original copy \(r\) precedes the singleton \(a\), its only earlier nonzero living input is the earlier original copy \(p\) at \(\xi\). Since both \(E_1\) errors are quiet, \(I_1(\xi)=0\) and this single input contributes zero after multiplication by \(\xi\). It contributes zero also to \(E_2\). Thus both original squared-mask errors at the pair are \(-I_2(\xi)\). Their actual ordinary signed pool vanishes (true \(F_7\) fit, opposite extra entries) and the ordinary weight pool is nonzero. Hence \(I_2(\xi)=0\). Together with \(I_1(\xi)=0\) and \(I_2(a)-\xi I_1(a)=0\), these are the three true degree-at-most-six left primitives of the [lower quartic obstruction](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-quartic/README.md). The hull and its degree are exactly as in that obstruction. Therefore in the first-ghost order **\(r\) must follow \(a\)**. This is a restriction on the two literal original indices, not an assumption of equality at the higher error grades.

## 4. Exact error filters on the finite hull set

The original four \(E_7\) probes from the preceding proof give the first four signed numerical moments of any genuine \(F_8\) error. On these six distinct groups, the Lagrange null space has linear-numerator form \((u+v x)/H'(x)\); the literal singleton zero has pure value zero, so \(u=0\). The three original \(E_6\) probes in the \(F_9\) pairing give the degree-at-most-two numerator; the same actual singleton zero removes its constant. Thus the exact raw error relations at proper singleton \(x\) are
\[
                  M_x E_3(x)=\ell x,\qquad
                  M_x E_4(x)=\mu x+\nu x^2 .
\]
Each identity refers to the original pure errors, not to the error of a folded tableau at the ghost. For the ghost group itself it holds with the **signed pooled error** \((b_p E_j(p)+b_r E_j(r))/(b_p+b_r)\).

Here is a direct numerical-root filter using no unknown tableau coefficient. At any proper root \(x\) of \(H\), its \(M_x\) can be computed from the full hull alone, as \(-\int_0^1 X(1-X)[G(X)-G(x)]/(X-x)\). The divided difference is a polynomial and this equality uses \(G(x)=0\). At \(a\) set
\[
 (D_a,T_a)=
 \begin{cases}
  (\xi^2 I_1(a)-I_3(a),\ \xi^3 I_1(a)-I_4(a)) & \text{ghost first},\\
  (-I_3(a),\ -I_4(a))&\text{ghost second}.
 \end{cases}
\]
These are the actual \(E_3(a),E_4(a)\): the first case has only \(\xi\) among earlier nonzero living clocks, and the second has none. At \(b\) both orders have the two earlier nonzero clocks \(a,\xi\). The two-base recurrence with \(E_1,E_2\) quiet gives
\[
 \begin{aligned}
 D_b&=(a+\xi)I_2(b)-a\xi I_1(b)-I_3(b),\\
 T_b&=(a+\xi)(I_3(b)+D_b)-a\xi I_2(b)-I_4(b).
 \end{aligned}
\]
Require
\[
                  bM_aD_a-aM_bD_b=0,\qquad
                  \ell=M_aD_a/a .
\]
At \(c\) the three earlier nonzero clocks are \(a,\xi,b\). If \(e_1,e_2,e_3\) are their elementary symmetric polynomials, the next actual raw mass is
\[
   M_c E_4(c)= e_1(M_c I_3(c)+\ell c)-e_2 M_c I_2(c)
                                     +e_3 M_c I_1(c)-M_c I_4(c).
\]
Consequently the three data points at \(a,b,c\) with ordinates
\[
                  M_aT_a/a,\quad M_bT_b/b,\quad M_c E_4(c)/c
\]
must lie on one affine line. This is a second exact scalar filter, a three-by-three determinant. These two filters use the same \(J\), the same hull, and the same chronological assignments, in contrast to the independent symmetric norm zeros. The derivation uses only recurrence of genuine earlier inputs at the retained singleton rows, so it allows the later ghost original index \(r\) anywhere after \(p\).

One also obtains timing-dependent filters at the **original ghost pool**. If \(r\) precedes the effective singleton \(b\), all earlier possible nonzero clocks at either original ghost receiver are among \(a,\xi\). Apply the two-base recurrence to the **ordinary weighted pool** of their actual inputs. The \(E_1,E_2\) pools are zero, so the pooled \(E_3,E_4\) are respectively
\[
 \begin{aligned}
 D_\xi&=(a+\xi)I_2(\xi)-a\xi I_1(\xi)-I_3(\xi),\\
 T_\xi&=(a+\xi)(I_3(\xi)+D_\xi)-a\xi I_2(\xi)-I_4(\xi).
 \end{aligned}
\]
They must satisfy \(M_\xi D_\xi=\ell\xi\) and \(M_\xi T_\xi/\xi\) on the same affine line. If \(r\) follows \(b\) but precedes \(c\), use the three-base recurrence at the pooled ghost with bases \(a,\xi,b\), yielding
\[
       M_\xi E_4^{\rm pool}(\xi)
         =e_1(M_\xi I_3(\xi)+\ell \xi)-e_2 M_\xi I_2(\xi)
                                      +e_3 M_\xi I_1(\xi)-M_\xi I_4(\xi).
\]
Its ordinate divided by \(\xi\) is again on the same line. If \(r\) follows \(c\), these ghost-specific recurrences give no additional equation at the cited grades. All values divided out in these filters are actual nonzero proper clocks or the nonzero ordinary pair total.

This gives exact additional constraints and removes one entire physical timing and every dormant label. The finite algebraic intersections of Section 2 have not been enumerated or proved empty by these filters.
