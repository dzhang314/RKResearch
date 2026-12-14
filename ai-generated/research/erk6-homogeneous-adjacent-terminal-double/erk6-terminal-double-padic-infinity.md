# The terminal and fourth-stage clocks cannot escape at 23

This is one step in the [complete characteristic-zero exclusion](README.md); statements about remaining cases below refer only to this step.

For the remaining five-clock adjacent-terminal-double chart, every characteristic-zero solution of the necessary equations has \(23\)-adically integral terminal clock \(x\) and fourth clock \(z\), in every embedding of its clock field into \(\overline{\mathbb Q}_{23}\). This does not prove good reduction or exclude the characteristic-zero list. The finite reduction (V5) already makes the clocks algebraic; this argument concerns their valuations only. All limits below are in a finite extension of \(\mathbb Q_{23}\), with the valuation normalized by \(v(23)=1\).

## 1. The terminal clock is integral

Suppose \(v(x)<0\), and put \(t=1/x\). Write \(R(x,z)=\sum_i x^i R_i(z)\) for the V5 stage-four sextic. Its degree in \(x\) is eleven and
\[
 R_{11}(z)=135000(5z-3)(17z-12)(12z^2-15z+4)^2. \tag{1}
\]
The leading \(z\)-coefficient and constant coefficient of (1) are units at \(23\). Thus in \(t^{11}R(1/t,z)=0\), the highest \(z\)-power would dominate if \(v(z)<0\), and the constant would dominate if \(v(z)>0\). Necessarily \(v(z)=0\). The reduction of (1) gives two simple branches and the two conjugate double branches below.

**Simple branches.** A simple residue lifts to the power-series branch \(z(t)\) with \(z_0=3/5\) or \(12/17\) and linear term \(-R_{10}(z_0)/R_{11}'(z_0)\). For an early clock \(c_i\), rescale its barycentric denominator and integral numerator by \(t\): explicitly replace the factor \(c_i-x\) or \((s-x)\) by \(tc_i-1\) or \((ts-1)\), respectively. Reconstruct the pairs of the first four clocks using the singleton identity and the two row sums. Replacing each cubic rate factor \(c_i-x\) by \(tc_i-1\) gives \(t^3\) times the centered residual. Its constant term is exactly zero. Its linear term, in the quadratic algebra of the earlier clocks, is \(1/51-a/6\) at \(z_0=3/5\), and \(-35/2256-25a/564\) at \(z_0=12/17\), where \(a=c_2\). The checker verifies that both norms are \(23\)-units, together with the denominator guards; there is no zero for \(v(t)>0\).

**Double branches.** The quadratic \(12y^2-15y+4\) is irreducible modulo \(23\). Lift a residue root to its exact root \(y\); then \(R_{10}(y)=0\). The dominant terms for \(z-y\) are
\[
 A_y(z-y)^2+B_y t(z-y)+C_y t^2,\qquad
 (A_y,B_y,C_y)=\bigl(R_{11}''(y)/2,R_{10}'(y),R_9(y)\bigr).
\]
The extreme coefficients are units, so dominance forces \(v(z-y)=v(t)\). The residue of \(u=(z-y)/t\) is therefore a root of \(A_yu^2+B_yu+C_y\). Its discriminant is a unit, and both branches lift by Hensel's lemma. Let \(L=z^2-\alpha z+\gamma\), with \(\alpha,\gamma\) as in the geometric equations. The leading coefficient of \(L/t\) on such a branch is \((2y-5/4)u_0+y/16-2/45\). It is a unit, and the resulting limit \(\sigma=\lim tS\) and \(\sigma-1\) are units too. Thus the monic quadratic for the two scaled clocks \(ta,tb\) has the two simple limits \(0,\sigma\); exactly one earlier clock grows, and both chronological placements are tested.

The checker then uses exact Laurent jets for the pair-implied centered residual, multiplied by \(t^3\) and by the square of the early pair pivot. Below order \(t^6\) (finite clock first) or \(t^7\) (large clock first), the coefficients vanish **exactly**. The first nonzero coefficient has unit norm in the \(y,u_0\) tower in each placement. The jet arithmetic tracks the known precision under every Laurent division; the two checks are known through orders ten and eleven, respectively. All divisions extract a power of \(t\) and invert a series with unit leading coefficient. This, and the simple Hensel branches, ensure integrality of the later coefficients after the displayed leading power is removed, so the nonzero leading terms cannot cancel at \(v(t)>0\). This excludes \(v(x)<0\).

## 2. The fourth clock is integral

Now suppose \(x\) is integral but \(v(z)<0\), and put \(t=1/z\). The residue of \(x\) must lie on \(r_6=0\), because \(t^6R(x,1/t)=0\). Modulo \(23\), \(r_6\) has simple irreducible factors of degrees \(1,4,6\), coprime to \(x(x-1)(3x-2)(4x-3)\). The other two earlier clocks are integral: their limiting sum and product are \(\alpha(x),\gamma(x)\). On each of the three residue fields their quadratic, together with \(0,x\), has distinct clocks, verified by unit norms.

The four finite clocks are \(0,a,b,x\). Write \(P_i^0\) for their nodal derivative at a finite clock \(c_i\), \(\bar P_z=t^4\Pi'(z)\), \(\bar J_i=tJ_i\), and \(\bar\mu=t^2\mu,\ \bar\nu=t^2\nu\) for the pair parameters in the V5 singleton formula. The first two early row sums show these scaled parameters are integral: the limiting early two-by-two system has nonzero pivot (all four finite clocks are distinct). The singleton-pair formula gives, for \(i\) among \(0,a,b\),
\[
 \bar P_z W_{iz}
 =\frac{(tc_i-1)\big(\bar\nu+t(\bar\mu+c_i\bar\nu)\big)}{P_i^0}
 -\frac{t^3(\bar J_i-tJ_z)^2}{2(tc_i-1)P_i^0}.
\]
The actual stage-four row sum is \(\sum_i W_{iz}=m_z z=t^3J_z/\bar P_z\). The barycentric sums of degrees \(0,1,2\) vanish over the four finite clocks; omitting \(x\) gives the corresponding negative contribution from \(x\). Thus
\[
 \bar\nu=-\frac{t\bar\mu}{1+tx}+O(t^3),\qquad W_{iz}=O(t^2).
\]
Here \(O(t^k)\) means divisible by \(t^k\) in the valuation ring. Every centered-cubic term involving stage four vanishes in the residue, because its one growing rate factor has valuation only \(-v(t)\) and the needed other early masses are units. The residue of the centered-cubic residual is
\[
 -a x(a-x)(b-x)\,W_{ab}^{(0)}-(1/2-x)^3/6 ,
\]
where \(W_{ab}^{(0)}\) is computed from the limiting four finite clocks with \(\bar\nu=0\). Its quadratic norms on the degree \(1,4,6\) residue factors are respectively \(10\), \(-9x^3+7x^2-2x+6\), and \(10x^5+9x^4+7x^3+3x^2+8x-10\) modulo their defining factors. Each is nonzero, excluding \(v(z)<0\).

## Scope and remaining obstruction

The checker uses the hash-pinned V5 symbolic prefix to form \(R\), then small exact algebraic and Laurent computations; it stores no generic projections. The prior mod-23 saturated emptiness is not lifted. Even with integral \(x,z\), their difference, the rational-geometry denominator, other clock differences, or pair/weight guards can vanish in the residue field. For example the reduced **geometry** equations already admit \(x=z=3\), with the other early quadratic \(a(a-5)\), despite \(r_6\) and the rational-geometry denominator remaining units there. This is a boundary illustration, not a residue solution of the full candidate system. A proof would still have to control such finite degenerations, including possible earlier-clock poles near the geometry denominator, or give a directly verified saturated identity over characteristic zero.
