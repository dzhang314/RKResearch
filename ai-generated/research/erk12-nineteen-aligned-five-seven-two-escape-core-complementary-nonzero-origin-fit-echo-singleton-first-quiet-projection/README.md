# The first additional quiet site gives a unit-led scale projection

**Theorem.** Consider the real nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=\lambda=0,\ \mu\ne0,\ N_1(X)=\nu X\ne0,\ R_3(0)\ne0\), clean physical7 and singleton numerical origin. Then \(S=c_6/c_3\ne4\). Every actual \(S\) is a root of an exact nonzero polynomial of degree **3280**, with unit leader at **65537**. Every actual pair \((S,t)\), \(t=c_3\), is algebraic and integral at a common place over that prime. Both are units there, as are \(S-1,S-2,S-4\). There are at most 16,400 pairs of scale candidates. This is a necessary projection and good-place result, not a chart exclusion. It neither asserts that residue candidates lift nor changes the unrestricted real ERK12 interval **19–20**. Exact written mathematics with replay, not native Lean.

## 1. The first additional quiet site must satisfy a degree-four equation

Keep the [original six anchors and the marker](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-origin-fit-echo-singleton-finite-scales/README.md#1-the-actual-six-known-living-anchors). In particular \(t\ne0,\ S\notin\{0,1,2\},\ D_5(2t)\ne0\); clean5 and clean7 are at \(2t,St\). In normalized units \(X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\) they have \(W_5=-4/3,\ W_7=-S^3T/12\), where \(T=3S^2-15S+20>0\). The true marker satisfies
\[
 L(S,t)=\frac{16D_5(St)-S^3T D_5(2t)}{S-2}=0,\qquad
 D_5(c_i)=-3D_5(2t)W_i/4
\]
on other nonendpoint living positions. The three living active labels are the roots of the actual cubic
\[
 R_\kappa(x)=x[(S-4)x^2+6tx-2St^2]+\kappa(x-t)(x-2t)(x-St)
\]
for a real \(\kappa\). Set \(r(X)=R_\kappa(tX)/t^3\), so the numerical relation on every raw nonzero-\(v\) site is \(r(X)=(2-S)V\).

Take the grade-five numerical column formed from \((r(X)-(2-S)V)(X-2)(X-S)\) by subtracting its literal2 component via \(d/d_2\) and subtracting \(2Sr(0)(e_1-e_{19})\). The latter column belongs to grade five by the [original lower marker](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#3-the-original-origin-depending-on-the-intercept); its scalar part is \(-D_5(c)\). Therefore the compensated column vanishes at literal1, literal2, all raw positions, clean5 and clean7, and also **all three** living active positions because \(r=V=0\) at them. Let \(tz\) be the clock of the first of the three remaining nonendpoint living sites. By strictness, the normalized advance by \(A/t\) is zero there and also at clean5 and clean7. A potentially nonzero literal terminal read cannot precede any of those sites.

The scalar part of this advance is the explicit polynomial
\[
 J(X)=\int_0^X\bigl(r(y)(y-2)(y-S)+2Sr(0)D_5(ty)\bigr)\,dy .
\]
The grade-six pure part on living sites is \(W\) times an affine function of \(X\). Its values are set by the two known zero reads at 5 and 7, so the third zero read, with the genuine marker multiplied in, gives
\[
 (S-2)S^3T D_5(2t)J(z)
 -D_5(tz)\{S^3T(S-z)J(2)+16(z-2)J(S)\}=0.
\]
Divide this polynomial by the exact factor \(z-2\). Its resulting value at \(z=S\) is an exact multiple of \(L(S,t)\); subtract that value before dividing by \(z-S\). Both clock factors are nonzero for the chosen first additional site because living labels are distinct. The result has exact factor \(S^3(S-2)\), also nonzero. Finally reduce its powers of \(S\) from eight to three by subtracting multiples of \(L\): all five leading divisions over \(\mathbb Q[t,\kappa,z]\) are exact. Call the remaining polynomial \(H\); its separate degrees in \(S,t,\kappa,z\) are \((3,9,1,4)\). None of these steps divides by a marker value. The actual first additional site is a zero of \(H\).

## 2. Express the true living cubic by a fixed rational adjugate

Write \(F_2(x)=(x-2t)(x-St)\). The full nonendpoint living hull \(L_8\) is proportional to \(F_2 R_\kappa K_3\) for a monic cubic \(K_3\). Its three roots are precisely the three remaining sites, so \(K_3(tz)=0\) at the site of §1. None of the eight living labels is a root of \(D_5\) by the exact nonzero radial marker and individual nonzero \(Bw\).

Modulo \(D_5\), the [exact living-hull interpolation](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#2-the-two-exact-cauchy-identities) gives \(L_8\) proportional to \(\rho=x(1-x)P_6(x)\), with \(P_6'=42D_5,\ P_6(0)=1\). The scalar is nonzero. Multiplication by \(F_2R_\kappa\) in \(\mathbb Q[x]/(D_5)\) has the explicit five-by-five matrix \(M\) in the monomial basis, over the ring of scale polynomials. It is invertible on the actual tableau because \(F_2 R_\kappa\) is nonzero at every fixed interior root. The adjugate applied to \(\rho\bmod D_5\) gives five polynomial coefficients \(I_0,\ldots,I_4\). Then \(Q=I_4=0\) and \(I_3\ne0\) at the actual parameters, and \(K=\sum_{i=0}^3 I_i x^i\) is proportional to the actual \(K_3\). The replay checks the complete adjugate identity.

The degree bounds for \(Q\) and \(K(tz)\) are \((8,20,4,0)\) and \((8,23,4,3)\), respectively. Use homogeneous resultants with the indicated degree caps and define the formal polynomials
\[
 V=\operatorname{Res}_{z}^{3,4}(K(tz),H),\quad
 I=\operatorname{Res}_{\kappa}^{4,19}(Q,V),\quad
 \mathcal D=\operatorname{Res}_{t}^{5,856}(L,I).
\]
A common finite root still implies vanishing when degrees drop. Every actual scale therefore has \(\mathcal D(S)=0\). By counting the two types of row in each Sylvester determinant, \(V\) has separate degrees at most \((41,119,19)\) in \(S,t,\kappa\); \(I\) has degrees at most \((316,856)\); and \(\deg\mathcal D\le5004\).

## 3. Three exact projection factors

Let \(\ell\) be the leading \(t\) coefficient of \(L\), namely \(-10560S^3(S-4)\). The product formula gives \(\mathcal D=\ell^{856}\prod_{L(S,t)=0} I(S,t)\) on the generic fibre, including multiplicities. Work over order-of-vanishing valuations of algebraic functions of \(S\).

At \(S=0\), every \(t\)-root has valuation \(-3/5\): the constant of \(L\) has valuation zero, the leading coefficient has valuation three, and all intermediate coefficients lie strictly above their connecting line. Write \(\pi^5=S\) and measure valuation in units of \(\pi\). After weighting \(\kappa\) by three and also \(z\) by three, the replay verifies from the exact monomial supports: \(Q\) has valuation at least \(-24\), \(K(tz)\) at least \(-24\), and \(H\) at least \(-6\). Scaling the degree-\((3,4)\) resultant by \(z=\pi^3 u\) costs \(36\), so \(V\), with weighted \(\kappa\), has valuation at least \(4(-24)+3(-6)-36=-150\). Scaling the next resultant by \(\kappa=\pi^3 v\) costs \(228\), giving \(I\) valuation at least \(-1284\) in units of \(\pi\). There are five \(t\) roots. Including \(\ell^{856}\) yields \(\operatorname{ord}_{S=0}\mathcal D\ge3\cdot856-1284=1284\).

At \(S=4\), the leading \(t\) coefficient has valuation one and the degree-four coefficient is nonzero there. Exactly one \(t\)-root has valuation \(-1\) and the other four are integral. On the pole branch, weight both \(\kappa\) and \(z\) by one in \(S-4\). The exact support minima are \(-16,-16,-3\) for \(Q,K(tz),H\) respectively; reversing the two scalings gives \(V\) valuation at least \(-85\) at weighted \(\kappa\), and \(I\) at least \(-720\). The other branches give nonnegative valuations, so \(\operatorname{ord}_{S=4}\mathcal D\ge856-720=136\).

For the third factor, substitute \(\kappa=4-S+t\,\xi\). All coefficients of \(Q,K\) are then divisible by \(t^4\) (each entry involving \(F_2R_\kappa\) acquires a factor \(t\) in the four-column minors). The leading \(z^4\) coefficient of \(H\) is divisible by \(t\), so \(t^3H(x/t)\) is polynomial. Changing \(z=x/t\) in the first resultant gives exactly the prefactor \(t^{12-9}\) when using \(K(x)\) and \(t^3H(x/t)\). Consequently \(V\) after the \(\kappa\) substitution is divisible by \(t^{3+16}=t^{19}\). Undoing the \(\kappa\) coordinate change in the next resultant gives \(t^{19\cdot4+4\cdot19-76}=t^{76}\mid I\). The product formula now gives \(L(S,0)^{76}\mid\mathcal D\): the product of the \(t\)-roots is \(-L(S,0)/\ell\), and the leftover factor is the padded resultant of \(L\) and \(I/t^{76}\) in degree cap 780.

The three factors are pairwise coprime. The exact quotient
\[
 \mathcal D_*=\frac{\mathcal D}{S^{1284}(S-4)^{136}L(S,0)^{76}}
\]
has degree at most 3280. Since \(L(S,0)=(S-2)^2(3S^2+3S+2)\), nothing in \(L(S,0)\) is zero at an allowed real \(S\).

## 4. Exact interpolation and the \(S=4\) chart

At prime 65537 the replay evaluates the formal \(\mathcal D\) at 5005 distinct values of \(S\) where \(\ell\ne0\). For each \(t\)-factor it obtains the first resultant by its 20 values of \(\kappa\), sufficient by the proved degree cap 19; then it computes the next resultant and its norm with the correct multiplicity of the \(t\)-factor. Fixed-degree resultant values are preserved even if one input loses degree; simultaneous drops have zero value. Thus interpolation of the 5005 values uniquely certifies the exact reduction of the degree-at-most-5004 polynomial. The actual residue degree is 5004, so the characteristic-zero polynomial has that degree and unit leader. All rational coefficient reductions check denominators. The three exact divisors also have unit leaders, so their polynomial quotient is integral at the prime, and its reduction has full degree 3280. This reduction is coprime to \(S(S-1)(S-2)(S-4)L(S,0)\). Its four residue multiplicity classes have respective squarefree degrees \(1080,180,20,2\); these are 1282 distinct residue degrees, not alleged lifts.

For \(S=4\) take the original \(L(4,t)\), which has exact degree four and unit leader, hence any actual \(t\) would be integral. Over each of its residue factor fields \(Q,V\) retain degrees \(4,19\) in \(\kappa\) and have constant gcd. The \(Q\) leader is a unit, so an actual \(\kappa\) would also be integral at an extension of the same place, contradiction. Thus \(S=4\) is excluded separately; it was not silently lost in the projection division.

Every other actual \(S\) is integral from the quotient's unit leading coefficient, and \(S,S-1,S-2,S-4,L(S,0)\) are all units at a place above 65537. The actual \(t\) is integral there from the unit leader of \(L\), and nonzero in residue because \(L(S,0)\) is a unit. In each case the necessary \(L\) still has degree five. This proves the pair count and the common good-place assertion without claiming every algebraic candidate or \(\kappa\) is already resolved.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
