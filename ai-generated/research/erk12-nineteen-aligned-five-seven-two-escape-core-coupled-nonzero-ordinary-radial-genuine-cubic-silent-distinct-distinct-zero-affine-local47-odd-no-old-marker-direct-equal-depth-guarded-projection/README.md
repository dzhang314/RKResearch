# The equal-depth leftover clock has a direct degree-five law

**Proposition.** In the [paid no-old-marker residue chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-cubic-affine-depth-split/README.md), with the same original zero-scaled-square \(q\)-pole assumptions, equal midpoint depth requires
\[
 E(t)=-3t^4+2t^3+15t^2-5t-3,\qquad
                r=\frac{2E(t)}{3L(t)+E(t)}
       \quad\text{over the actual residue field at }47 .
\]
Both \(E\) and the denominator are units at any such point. In rank three the remaining old profile and the original filled compatibility can be evaluated from this ratio by the bounded-degree procedure below. These are necessary tests only. No scale census or unrestricted ERK12 improvement is asserted; the real interval is **19–20**. Source-only derivation.

## 1. Recover the non-midpoint row directly from the old quartet

Write \(g_X=t^{-4}g_Z(tX)\), \(P^\#=g_X/g_X(0)=g_Z(tX)/5\), \(J=X^2-5X-9\), and use the normalized-\(X\) quartic coefficients \(A_p,B_p\) of the [rank proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-rank-and-filled-filters/README.md). The four original marker reads are equivalent to an equality with right side divisible by \(g_X\) and of degree at most five. Using the two independent polynomials \(D_5(tX)\) and \(X P^\#\) as the basis for this two-dimensional space, write their exact residue identity as
\[
 A_p L_D-B_p L_Z=-2j_c\alpha D_5(tX)+2j_c\beta X P^\# .
\]
The pair \((\alpha,\beta)\) cannot be both zero for an actual nonzero kernel: \(X^2\mid B_p\) and the unit \(A_p(0)=2j_c\) would then give \(X^2\mid L_D\), forcing both affine polynomials to vanish. Comparing the constant and linear coefficients determines
\[
                         L_D=\alpha(1+sX)+\beta X ,
\]
where \(s=b_0(2-r)/(2r)\), as in the exact fifth-row proof. This derivation does not divide by \(\alpha\) or \(\beta\).

To see which coefficient is relevant, use
\[
  (X-2)\bar H=X(A_p L_D-B_p L_Z)-12\bar P L_Z .
\]
At the fixed \(\mu=1/(2t)\), both \(D_5(t\mu)\) and \(\bar P(\mu)\) vanish, whereas \(P^\#(\mu),\mu,\mu-2,j_c\) are units by the fixed simple midpoint, unit scale, and the off-filled restriction. Therefore \(\bar H(\mu)\ne0\) if and only if \(\beta\ne0\). In the original equal-depth branch this unit head was already earned by the true evaluation \(H(\mu)W(\mu)=-\epsilon_u\Theta(\mu)\). No chronological conclusion is drawn from a reduced zero.

The residual after moving the prescribed right side to the left must be divisible by \(B_p=3X^2J\). The \(X^2\) part was just paid. Modulo \(J\), its \(\alpha\)-column, after division by the unit \(j_c\), is \((F_0,12F_0)\) by the [shallow coefficient identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-cubic-affine-depth-split/README.md#1-the-fifth-clock-read-is-exactly-one-cubic-not-two-independent-equations). Write
\[
 A_p/j_c-2 P^\#\equiv q_0+q_1X\pmod J .
\]
The \(\beta\)-column is \(X(q_0+q_1X)\bmod J\), i.e. \((9q_1,q_0+5q_1)\). Subtract \(12\) times the constant row from the linear row. This leaves exactly \(\beta(q_0-9q_1)=0\). Using the earlier \(a_0,a_1\) for \(A_p/j_c\bmod J\) gives \(a_0-9a_1=5+3Lv\), where \(v=r/(2-r)\). For a second explicit check, the two coefficients of \(P^\#\bmod J\) are
\[
 P_0^\#=(24t^4-90t^3-27t^2+5)/5,\qquad
 P_1^\#=(27t^4-68t^3-15t^2+4t)/5 .
\]
Consequently \(q_0-9q_1=3Lv-E(t)\) with the displayed quartic \(E\). Thus equal depth gives \(3Lr=E(2-r)\). As \(L,r,2-r\) are units, \(E\) is a unit and \((3L+E)(2-r)=6L\) pays the other denominator. No leading coefficient of the old clock determinant was inverted. The affine law also applies to any purely algebraic pencil kernel with \(\beta\ne0\), without calling such a kernel a tableau. In particular an abstract rank-two kernel space maps injectively to the two coordinates \((\alpha,\beta)\); it has vectors with \(\beta\ne0\), even though some other vectors are shallow.

## 2. Saturate exactly, then check one low-dimensional original profile

Write \(D_e=3L+E,\ N_e=2E,\ W_t=V_0-L\). On the residue law,
\[
 s=3W_t/(2E),\qquad Lv=E/3,\qquad
 V_F=(7E/3+C_t)E^2+81W_t^2+\tfrac32(15t-7)W_t E .
\]
Thus \(V_F=E^2 F_0\). At a true rank-three equal-depth point \(F_0\ne0\), by the exact depth/cubic split and \(r,2-r\) units. \(\beta\ne0\) was independently paid. Given any candidate in this locus, use the no-inversion scaled choice
\[
                   (\alpha,\beta)=(-9q_1,F_0).
\]
It solves both reduced rows and has \(\beta\) a unit. In particular a possible zero \(\alpha\) is retained. Recover \(L_D\) as above, and \(L_Z\) by exact division of
\[
       A_p L_D+2j_c\alpha D_5(tX)-2j_c\beta X P^\#
\]
by \(B_p=3X^2J\). Those coefficients are fixed and no old clock is inverted by this division. Substitute the original \(\bar H=G_c L_D-N_{\rm old}L_Z,\ \bar I=Z_c L_D-D_{\rm old}L_Z\), where \(D_{\rm old}\) is the original base denominator (not \(D_e\)). The divisor \(g_X\mid\bar H\) follows from the marker equality and the unit value \(g_X(2)\); monic division gives \(h_1=\bar H/g_X\). The [literal and filled compatibility](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-no-old-marker-rank-and-filled-filters/README.md#2-rank-three-makes-the-original-filled-compatibility-checkable-without-inversion) then tests
\[
     B_2=(\bar m h_1-p_1\bar I)/(X-1),\qquad
     \widehat B_2(2,1)\widehat B_2(-h_b,h_a)=0,\qquad h_1=h_aX+h_b .
\]
The literal division is exact, and the second value is always the padded binary one, not an affine evaluation which could miss infinity or a repeated literal label. No assertion about the remaining true square or the actual clocks at stages \(11,12\) is used here.

For the [canonical primitive integer \(F\)](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md), form the homogeneous substitution
\[
                       F_e(t)=D_e(t)^{36}\,\bar F(t,N_e(t)/D_e(t)).
\]
This expression means \(\sum f_{ij} t^i N_e^j D_e^{36-j}\), not inversion at a possibly forbidden root. Its degree is at most \(126+36\cdot5=306\); the degree-six or determinant-denominator substitutions are not needed. If \(F_e\) is nonzero, define its paid support by saturating with precisely
\[
                 t\,D_5(2t)\,L\,E\,D_e\,V_F .
\]
All these factors are units at an actual rank-three equal-depth point, and their product pays \(r\), \(2-r\), \(j_c\), \(F_0\), and the old scaled coefficient divisions, without requiring \(W_t\ne0\), a unit \(K\), or integral actual monic old quadratics. The proof must not remove more factors just because some other original presentation degenerates. In the quotient by the saturated polynomial all required units follow by polynomial Bezout, even if the polynomial is not squarefree. The above reconstruction is purely in degrees at most five in \(X\), plus exact monic divisions. Taking the gcd with the binary filled product (represented by the same quotient arithmetic) gives another necessary residue support. A constant gcd closes this scoped leaf; a nonconstant gcd is not a lift. In the odd-degree residue field any surviving irreducible factor of even degree is impossible. A linear scale factor makes \(r\) rational and is excluded by the [paid rational-affine result](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-zero-nine-complete/README.md#3-what-this-closes-and-what-it-does-not). A remaining odd degree greater than one has no physical interpretation without further tests.

This is a fixed proposed finite calculation, not a completed replay. If \(F_e\) vanishes identically or an asserted exact algebraic reconstruction fails in a replay, none of its unfinished steps provides an exclusion.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
