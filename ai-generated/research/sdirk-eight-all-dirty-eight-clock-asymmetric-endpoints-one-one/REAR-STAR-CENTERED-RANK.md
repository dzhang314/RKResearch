# Centered reflected star: exact rank-safe fit and singular-rank exclusion

**Result (2026-11-28).** Over every characteristic-zero field, the all-dirty eight-clock strict ten-stage SDIRK order-eight chart with D/S endpoints, exactly one doubled label in each actual end triple with different visible doubled labels, true front arithmetic, and a true reflected star cannot have a singular pure quartic coefficient fit \(\Delta=0\). No parity of \(F\), positive weights, or ordinary quartic split is assumed. Both actual reflected star orders are included.

## Centered star interpolation with no division by \(\Delta\)

Use the [arithmetic/different-double chart](FRONT-ARITHMETIC-OTHER-CONSTANT.md) without its constant-\(F\) hypothesis. \(\Phi,T\) are the actual front quadratics interpolating \(L_4/g,g\), \(a=-h\) is the doubled first label, \(b=h\) the singleton final label, \(d\) the other doubled label, and \(y\) the rear interior singleton. The reflected star satisfies \(d+y=2h-2\). Put \(c=h-1,\ z=t-c,\ s=(d-c)^2\), and
\[
 R(z)=1-z^2/2,\qquad r=(2-s)/2 .
\]
The reflected actual residual values at \(d,y\) are \(r\), and at \(b\) the reflected residual is \(1/2\). Distinct physical labels and nonzero residuals give \(s\notin\{0,1,2\}\). This uses both actual orders of the star pair without reordering stages.

Expand
\[
 L_4(c+z)=k_0+k_1z+k_2z^2+k_3z^3+z^4,\qquad
 \alpha=2L_4(b)-k_0-k_1 .
\]
Define the quadratic
\[
 \Pi_s(z)=k_0+(k_2-\alpha)s+(k_1+k_3s)z+(\alpha+s)z^2 .
\]
At \(z=d-c,y-c\) one has \(z^2=s\), and then \(\Pi_s(z)=L_4(c+z)\) by expansion. At the endpoint \(z=1\) the displayed polynomial equals \((2-s)L_4(b)\). Thus \(\Pi_s/r\) is the actual quadratic interpolant \(\Phi_R\) of \(L_4/g^\star\) at the three reflected labels. Both coefficient vectors \(P_0,P_1\) in \(\Pi_s=P_0+sP_1\) are independent of \(d,s\).

The three paid rear quartic reads are equivalent, by interpolation, to the polynomial identity
\[
  \lambda\Phi-JT+\mu R=\Phi_R,\qquad \mu=J\lambda,\quad J=B\lambda\ne0 .
\]
Write \(\Delta\) for the determinant of the coefficient matrix of \((\Phi,-T,R)\) using the centered \(z\) coordinate, and \(C_i(s)=C_{i0}+s C_{i1}\) for the three column substitutions by \(\Pi_s\), with \(i=0,1,2\) referring to \(\lambda,J,\mu\). Then
\[
  \Delta(r\lambda)=C_0(s),\quad
  \Delta(rJ)=C_1(s),\quad
  \Delta(r\mu)=C_2(s).
\]
Cramer's adjugate identities do not require \(\Delta\ne0\). When \(\Delta=0\), all three \(C_i(s)\) vanish. When \(\Delta\ne0\), the remaining nonlinear pure equation is only quadratic in the squared actual offset:
\[
    r\Delta C_2(s)-C_0(s)C_1(s)=0.
\]
The three scales are reconstructed from the affine \(C_i(s)\). This last equation is an ingress for the separate full-rank chart, not a claimed exclusion of it.

## Complete exact singular proof

After clearing only supported denominators, \(\Delta\) has primitive degrees \((6,8)\) in \((h,u)\), where \(u\) remains the actual front arithmetic gap. Split on \(C_{01}\).

* If \(C_{01}=0\), actual \(C_0(s)=0\) gives \(C_{00}=0\). The exact \(u\)-projections of \(\Delta,C_{00},C_{01}\) have a common \(h\) polynomial of degree 8.
* If \(C_{01}\ne0\), use \(s=A/B=-C_{00}/C_{01}\) with nonzero \(B\). Reduce the original graph \(G(h,d,u)\) and the original minor \(01(h,d,u)\) in the same extension \(z_d=d-c,\ z_d^2=A/B\), keeping true \(B,A,A-B,A-2B\) guards. After clearing powers of \(B\), let their linear remainders be \(x+y z_d\) and \(X+Y z_d\). Actual common vanishing implies both \(Bx^2-Ay^2=0\) and \(xY-yX=0\). The latter is a same-sign condition on the single actual \(d\); no conjugate fit is assumed. Their two exact \(u\)-resultants with \(\Delta\) have a guarded common \(h\) polynomial of degree 64.

In both cases the only irreducible \(h\) factors are \(h-1\) and \(2h^3-2h^2-5h-2\), with respectively multiplicities \((5,1)\) and \((40,8)\). For \(h=1\), the exact common \(u\)-polynomial has only \(u=2\) and \(u=2/3\), removed by the true distinctness \(a+u\ne b\) and the true \(3u-2\ne0\) guard. For the cubic choose the simple \(p=17\) place \(\bar h=11\). In each branch at least one preserved full nominal \(u\)-degree and a linear joint \(u\)-gcd force \(\bar u=16\). At that pair one of the original \(d\) rows keeps full nominal degree and the joint gcd of its paid rows, including the original adjugate row \(C_1(s)=0\), is a unit. As in the [split-quartic proof](AFFINE-ARITHMETIC-LOW-PURE.md), both steps force integrality in a successive algebraic \(p\)-adic embedding. Unit gcd applies to every algebraic residue extension; no reduced true guard is inverted in this proof.

## Replay and Lean scope

Use Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python check_rear_star_rank.py

The independent `RK_MP_LIB` option is the guarded CRT backend used in the preceding packets. The native companion `../../lean/RKCert/Research/SDIRKEightAsymmetricRearStar.lean` checks the front arithmetic coefficient/drop identity and the two centered reflected star interpolation identities over the stated ring/field types. It was checked directly on pinned Lean 4.36.0, with only standard axioms. It does not formalize the physical phase ingress or the exact high-degree projections.

The independent [Init-only companion](../../lean/RKCert/Research/SDIRKEightAsymmetricRearStarCore.lean) checks the two centered interpolation identities and the equation at formal radius two on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. Cancellation by 2 is an explicit hypothesis in the last statement.
