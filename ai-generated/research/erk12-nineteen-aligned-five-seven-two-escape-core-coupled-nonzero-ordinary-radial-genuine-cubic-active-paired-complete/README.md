# The active genuine cubic radial marker cannot pair sixth and seventh

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0,\ M_3=XM_2\) and \(M_2\) genuinely quadratic, suppose the literal origin is \(h\)-active. Then physical sixth and seventh have distinct clocks. The [both-pairs exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-paired-same-ninth-exit/README.md) handled common eighth/ninth under the early pair; this proof handles distinct eighth/ninth and both possible old-marker pivots. The silent literal origin, distinct sixth/seventh, and genuine cubic \(M_3(0)\ne0\) remain outside this statement. Real ERK12 remains **19–20** unrestricted. Characteristic-zero written proof with exact replay, not native Lean.

## 1. Old paired equations and zero pivot

Keep all normalization, paired fit, and symbols \(t,A,B,S,K,J,\mathcal L,\sigma,N,\sigma_N\) from the both-pairs proof. The two old repeated head lines give \(m+W_{0,V}=\sigma K\), and \(P-W_0(X,0)=KN\) on the true scale curve \(\mathcal L(S,t)=0\). At a base receiver with nonzero clock away from \(2,S\) this says \(\sigma V=N\) without an inversion. The original grade-six rows are \(A_i+V(B_i-\ell_iJ)\), with the true compensated donor corrections. Their [combined equation](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-paired-exit/README.md#2-the-original-paired-base-marker) shows the adjacent later tap is zero when the two late clocks differ and the first donor rebate \(-5yJ(y)\) is nonzero.

If \(\sigma=0\), then \(S=(7A+16B)/(15A)\). Substitution in \(\mathcal L\) and clearing \((15A)^4\) gives only two irreducible factors of degrees 5 and 20. The quintic \(A-2B\) forces \(S=1\), already unavailable. At the degree-20 simple place \((p,t)=(17,16)\) the actual \(S\) is integral with residue 13. The following actual guards hold there:

* A base receiver at numerical zero has \(V=0\) and \(W_0=0\), duplicating the active origin. The filled pair labels \(2,S\) are unavailable.
* At normalized label \(1\), \(J=0\) and \(A_i(1)+B_i(1)=0\) from the earlier actual stage 3. At least one \(B_i(1)\) is a unit at the checked \(S\), and the original grade-six equation would give \(V=1\), again repeating the earlier row. This does not use the marker to solve for \(V\).
* Thus the first late receiver is away from those labels, its rebate is nonzero, and the distinct second late receiver has zero adjacent tap. The same original guards apply to it.

Therefore both late receivers solve the exact quadratic \(N/(X-1)=0\); at \(\sigma=0\), \(N(1)=0\) already. The quadratic has a unit leader and two simple residue roots in the degree-two extension at 17, avoiding the four forbidden labels. Both exact receiver clocks are integral and cannot lift the same simple residue root because they are distinct. Their nonzero heads (by \(Bv=hP_1(c)\) and the nonzero clock) give unknowns \(u_y=1/V_y,\ u_z=1/V_z\). The common original calibrations for \(i=0,1\) give
\[
 \frac{A_i(y)}{J(y)}u_y-\frac{A_i(z)}{J(z)}u_z
       =\frac{B_i(z)}{J(z)}-\frac{B_i(y)}{J(y)} .
\]
This determinant is a unit and both recovered reciprocals are units. The actual two active-origin squares then require one common \(k_5\) in their two linear equations \(V^2-VR_0=k_5(VR_1-3XW_0/2)\). Their coefficient-and-right-side determinant is nonzero at the place. This excludes \(\sigma=0\), without using the nonzero-pivot parameterization of heads or secants.

## 2. Nonzero pivot: recover a secant by cofactors and project the active square

If \(\sigma\ne0\), the old base head is \(G=N/\sigma\), with \(G(1)=1\), so the first late receiver again avoids \(0,1,2,S\) and has nonzero rebate. Distinct second clock implies zero adjacent tap and the same guards. The actual heads \(G(y),G(z)\) are nonzero by the active origin ordinary-product identity.

Set \(\Theta=12A\sigma=\sigma_N/(S-1)\) and \(P_*=12AN\). Form the three degree-at-most-three polynomials
\[
  P_*,\qquad C_i=\frac{\Theta A_i+P_*B_i}{J}\quad(i=0,1).
\]
These divisions by \(J\) are exact on the true scale curve: \(K\) holds on the two earlier full pair lines, and \(X-1\) holds by the actual head \(G(1)=1\). The exact replay uses numerator polynomial division and checks that all remainders vanish modulo \(\mathcal L\). Each row can be cleared by a nonzero scalar polynomial at actual \(S\); the only denominators apart from rational constants are products of \(S-1\) and \(T_2\).

The common grade-six calibrations say their ascending coefficient rows annihilate the vector with coordinates
\[
       L_j=G(z)y^j-G(y)z^j,\qquad j=0,1,2,3.
\]
Take the signed cofactor row \(r=(r_0,\ldots,r_3)\) and remove its common factor \(\sigma_N T_2\), a nonzero scalar on the current scope. If the coefficient rank is below three, all four deflated cofactors vanish. The exact gcd of their four resultants against \(\mathcal L\), up to constants, is \((A-2B)(A-704t^5)^3\). The two quintic fields are separately checked below, including this rank loss. Otherwise \(r\) is a nonzero multiple of \(L\), so
\[
 \delta=r_1^2-r_0r_2\ne0
\]
by \(L_1^2-L_0L_2=G(y)G(z)(y-z)^2\). Set \(s_N=r_1r_2-r_0r_3,\ \pi_N=r_2^2-r_1r_3\). The actual clock polynomial is \(\mathcal T=X^2-(s_N/\delta)X+\pi_N/\delta\).

Here \(\mathcal R=R_0+k_5R_1\) and \(q=-3k_5 X/2\); the true active origin, stage 3, and earlier paired anchors determine the cubic interpolants
\[
 R_0=f+\frac{2X(X-1)(X-S)}{S-2},\qquad
 R_1=-\frac{(3S-7)X(X-1)(X-2)}{2(S-2)^2},\qquad f=X^2(2-X).
\]
From the two true squares we obtain linearly dependent evaluations at \(y,z\) of the polynomials
\[
 U=\frac{P_*^2-P_*\Theta R_0}{X-1},\qquad
 V_s=\frac{P_*\Theta R_1-\frac32X(\Theta^2W_0(X,0)+\Theta P_*W_{0,V})}{X-1}.
\]
Their exact division follows from the actual third anchor; their degree is at most five. Clear their harmless \(S-1,S-2\) denominators. The divided two-point determinant
\((U(y)V_s(z)-U(z)V_s(y))/(y-z)\) is symmetric in \(y,z\). If \(U_i,V_{s,i}\) are coefficients and \(\mathcal H_0=1,\ \mathcal H_1=s_N,\ \mathcal H_j=s_N\mathcal H_{j-1}-\pi_N\delta\mathcal H_{j-2}\), then its value multiplied by \(\delta^4\) is exactly
\[
 \sum_{i>j}(U_i V_{s,j}-U_j V_{s,i})
             \pi_N^j\delta^{5-i}\mathcal H_{i-j-1}.
\]
This exact polynomial has bidegree \((63,100)\). After removing its two physical nonzero factors \(S-2\) and \(\sigma_N\), the remaining polynomial \(\mathcal C\) has bidegree \((61,95)\). Its exact resultant against \(\mathcal L\) has degree 470 and, up to constants, factors as
\[
          t^{11}(A-2B)^{10}(A-704t^5)^{41}F_{20}^{\,3}F_{52}F_{92}.
\]
All the named fields are irreducible by the exact factorization in the replay. \(F_{20}\) is the same degree-20 field as the zero-pivot field, but an actual component with \(\sigma\ne0\) must still be tested there. No leading coefficient of a physical residual is divided in forming any of these necessary resultants.

## 3. Exact exclusions of the five scale fields

* **The two quintics.** At \(A-2B=0\) remove the exact factor \(S-1\) of \(\mathcal L\), where actual \(S\ne1\). At \(A-704t^5=0\) the \(S^4\) coefficient of \(\mathcal L\) is exactly zero. At the simple scale places \((17,1)\) and \((23,5)\), respectively, the actual cubic has a unit leader. Its common gcd with all four deflated cofactors is constant, excluding rank loss, and its gcd with \(\mathcal C\) is also constant, excluding the rank-three case.
* **Degree 20.** The exact resultant of \(\sigma_N\) and \(\mathcal L\) is divisible by \(F_{20}\). At \((19,9)\) the full degree-four \(\mathcal L\) has simple residue roots; its gcd with each of \(\mathcal C,\sigma_N\) is \(S-13\). A shared root with \(\sigma_N\) exists in the exact splitting field, since the leader of \(\mathcal L\) is a unit and the exact resultant vanishes. Any actual \(S\) satisfying \(\mathcal C\) has that residue, hence equals the exact \(\sigma_N=0\) root by uniqueness of a simple lift. This excludes the nonzero pivot in this field.
* **Degree 52.** Write \(g_0+g_1 X=\delta^2(P_*\bmod\mathcal T)\). The common-root marker \(\delta g_0^2+s_Ng_0g_1+\pi_N g_1^2\) has exact resultant with \(\mathcal L\) divisible by \(F_{52}\). At \((37,3)\) the full degree-four \(\mathcal L\) has simple residue roots and its gcd with each of that marker and \(\mathcal C\) is \(S-4\). The same exact common-root and simple-lift alignment applies. At the actual \(S\), the polynomial marker vanishes and \(\delta\ne0\), so \(P_*\) vanishes at one of the two actual \(y,z\). Its active head \(G\) would be zero, impossible.
* **Degree 92.** At \((17,11)\) the full degree-four \(\mathcal L\) and \(\mathcal C\) have gcd \(S-4\). Here the cofactor denominator is a unit and the true \(\mathcal T\) is monic with two simple residue roots of \(X^2+X+16\) in the degree-two extension. The true heads and both paid grade-six donor rebates are units, and the actual active square coefficient determines \(k_5\), reducing to 9. Neither chronological ordering changes the resulting formulas.

For the two simple-lift alignments the residue field choices are made only after the characteristic-zero common-root existence from the exact norm. At every chosen place scale integrality precedes \(S\) integrality from its unit-led original equation, and clock integrality precedes any reduction of original stage rows. This covers every real embedding of each irreducible scale field.

## 4. Degree 92 fails at the actual tenth

The true original compensated combined equation at tenth gives \(\sum x_j\tau_j\Delta_j=X\sum\tau_j\Delta_j\) over the two untapped base donors \(y,z\). Off numerical origin the original lower marker gives \(\sum\tau_j\Delta_j=K(N-\sigma V)\). Neither donor clock nor either rebate is zero. If \(E_i^0(x_j)\) is its original donor residual before the affine \(L_i(X)\Delta_j\) rebate, the two moment equations show that its total contribution in row \(i\) is \(K(N-\sigma V)Z_i(X)\), with the affine polynomial
\[
 Z_i(X)=\frac{X-z}{y-z}\frac{E_i^0(y)}{\Delta_y}
        +\frac{X-y}{z-y}\frac{E_i^0(z)}{\Delta_z}-L_i(X).
\]
This is an identity in the two **actual** taps. Off the filled pair clocks \(2,S\) cancel \(K\); the original three equations have the form \(D_iV=H_i\), with
\[
 D_i=(B_i-\ell_i J)/K-\sigma Z_i,\qquad
 H_i=-A_i/K-N Z_i .
\]
Their degrees are at most one and four. The first two augmented determinant rows give a degree-at-most-five polynomial; its true padded roots are \(1,y,z\), so the remaining degree is at most two. At each old root some \(D_i\) is a unit, forcing the original old head and marker driver, an impermissible duplicate. The zero clock is handled differently: true \(V=0\) there and the three original unscaled grade-six rows have zero base terms and a unit rank-two donor matrix. Their taps and driver are zero, duplicating the literal origin. No lower-marker equation at an active numerical zero is used.

At a valid new clock, the residual second-degree polynomial has unit leader, reducing to \(X^2+4X+10\) in the late-pair residue extension. Every exact candidate is integral. For each original head relation \(D_iV=H_i\), its true square gives the necessary cleared identity
\[
        H_i^2-H_iD_i\mathcal R-qD_i(PD_i-mH_i)=0
\]
even at zero pivot. The common residue gcd of the residual quadratic and all three cleared squares is constant. Thus tenth is impossible, closing the distinct-late branch and completing the active sixth/seventh noncoincidence theorem.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
