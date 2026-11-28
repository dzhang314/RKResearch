# Two literal arithmetic openings: the forward and reflected residual fits are independent

**Result (2026-11-28).** Over every characteristic-zero field, in the strict ten-stage all-dirty SDIRK8 chart with eight distinct clock labels, D/S physical endpoints, one doubled label visible in each literal end triple with the visible labels different, and genuine arithmetic openings at both ends, the two residual interpolation polynomials \(T,R\) cannot be proportional. Both literal rear placements of the other doubled label are covered. Thus any remaining singular pure quartic fit in this arithmetic chart has a two-dimensional residual span. This does not decide that independent-span rank branch, the generic full-rank branch, or any reflected-star intersection.

## Exact reciprocal-gap coordinates

Orient the doubled endpoint first, with \(a=-h,b=h\), and let \(u,v\) be the actual nonzero front and reflected arithmetic gaps. As in the [prior actual degree check](AFFINE-ARITHMETIC-LOW-PURE.md), the forward residual interpolant \(T\) is genuinely quadratic. Its local normalized polynomial is
\[
 \tfrac12+B(u)(t+h)+A(u)(t+h)^2,\quad
 A(w)=\frac{(w-2)(w-1)^2}{2D_0(w)},\quad B(w)=1-w/2-wA(w).
\]
The actual reflected residual interpolant \(R\) uses \(v,h-t\) in this same formula. No independent degree assumption is made on \(R\). If \(R\) is proportional to \(T\), its endpoint value \(1/2\) makes the proportionality constant nonzero, so it too is quadratic and both \(A(u),A(v)\) are nonzero. Set \(\beta=B/A,\ \eta=1/(2A)\). Equality of the two monic quadratics gives
\[
 \beta(u)+2h=-\beta(v)-2h,\qquad
 h^2+\beta(u)h+\eta(u)=h^2+\beta(v)h+\eta(v).
\]
Consequently
\[
 4h=-\beta(u)-\beta(v),\qquad
 \beta(u)^2-4\eta(u)=\beta(v)^2-4\eta(v).
\]
These follow without a rank pivot on either constant or odd coefficient.

With \(r=(u-1)^{-1}\) and \(s=(v-1)^{-1}\) the exact formulas are
\[
 \beta(u)=-2(r^2+3r+1),\qquad
 h=\tfrac12\bigl(r^2+s^2+3(r+s)+2\bigr),\qquad
 \Xi(r)=4r^4+24r^3+52r^2+56r+40+\frac{32}{r-1}.
\]
Here \(\Xi(r)=\beta(u)^2-4\eta(u)\), and similarly at \(s\), with \(r,s\notin\{0,1\}\) from the true nonzero denominators. The [prior equal-gap and offset census](ARITHMETIC-OFFSET-MATCH.md) makes \(r\ne s\), so the divided difference of \(\Xi(r)-\Xi(s)\) is a true equation. In symmetric coordinates \(p=r+s,\ q=rs\), its numerator up to a nonzero rational scale is
\[
  (q-p+1)\bigl(p^3+6p^2+13p+14-(2p+6)q\bigr)-8 .
\]
This is a genuine polynomial of bidegree \((4,4)\) in the original \(r,s\). The replay also includes the already established signed gap and second-defect-square exclusions as guards; neither was proved using this new proportional-fit conclusion.

## True pure and graph equations

Let \(\Phi,\Psi\) be the quadratic interpolants of \(L_4/g\) on the front and \(L_4/g^\star\) on the actual reflected rear. The original paid quartic readings give
\[
  \Psi=\lambda\Phi-JT+J\lambda R .
\]
When \(R=\rho T\) with \(\rho=A(v)/A(u)\), this implies \(\Psi=\lambda\Phi+J(\lambda\rho-1)T\) and therefore \(\det(\Phi,T,\Psi)=0\), using their three coefficient columns. This determinant gate is valid even when the pure rank drops below two. It does not divide by a \(J\)-coefficient or assume a shared observed double.

The two literal rear placements have \(d=b-v,y=b-2v\) or \(d=b-2v,y=b-v\), with \(d\) doubled and \(y\) singleton. Their original graph is the same as in the [affine arithmetic ingress](FRONT-ARITHMETIC-OTHER-CONSTANT.md), with past constant-profile restrictions removed. Put \(x=a+u,z=a+2u,\ D=(t-a)(t-d),\ f=\operatorname{interp}_{a,d}(L_3/L_4)\), and \(N=(L_3-fL_4)/D\). The two reflected singleton rows determine \(\bar M=\lambda M\) by
\[
 \bar M=\operatorname{interp}_{b,y}(2N(b),N(y)/r_y),\qquad
 \ell_D=N(x),\quad \ell_N=g_x\bar M(x)=\lambda\ell_D .
\]
The front graph at \(z\) gives \(g_z\bar M(z)\ell_D-\ell_NN(z)=0\). Finally \(\Psi-\lambda\Phi\) is a multiple of \(T\); clearing parity-free quotient coefficients gives
\[
 \ell_D(T_2\Psi_i-\Psi_2T_i)-\ell_N(T_2\Phi_i-\Phi_2T_i)=0
 \quad(i=0,1).
\]
No rank or nonzero value of either quotient is assumed. Denominator removal involves the actual paid primitive guards, exact distinctness, \(L_4(a)L_4(d)\ne0\), the already available degree/profile exclusions, and the nonzero actual singleton graph values; the source checks support first.

## Complete exact projection and the finite place

The invariant row and the pure determinant numerator have bidegrees \((4,4)\) and \((28,25)\). Their exact \(s\)-resultant is nonzero of degree 106 in \(r\). Apart from one irreducible degree-90 factor, it is the already forbidden product \(r(r+3)(r-1)^6(r+1)^8\): \(r,r-1\) are genuine denominator exclusions, \(r+1\) gives \(u=0\), and \(r+3\) gives \(3u-2=0\). No conclusion relies on a bivariate gcd counting common points.

At the retained irreducible factor, \(p=19,\bar r=0\) is a simple residue place. The nominal \(s\)-degrees and reduced degrees of the invariant, pure determinant, front graph and two quotient scale rows are:

| Reflected placement | Nominal degrees | Reduced degrees |
|---|---|---|
| A2 | 4, 25, 49, 38, 36 | 4, 23, 43, 34, 30 |
| A3 | 4, 25, 46, 38, 36 | 4, 23, 40, 34, 30 |

The invariant retains its full degree four, and the pure pair gcd in the residue field is \(s^2+14s+14\). Already adding the genuine front graph makes the joint gcd one in both roles. Therefore \(\bar s\) cannot exist in any algebraic extension of the residue field. Indeed any putative characteristic-zero \(r\) lies in the degree-90 field, which embeds through the simple \(19\)-adic place. A nonzero invariant row with full leading degree forces \(s\) algebraic, then integral in an extension of that place. Its reduction would violate the joint gcd. In this step \(\bar r=0\) is permitted although \(r\ne0\) upstairs: **no true denominator or guard is inverted in the residue field**.

## Replay and native scope

Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_proportional_rank.py

The optional `RK_MP_LIB` is the existing guarded coefficient-bound resultant backend. The source `../../lean/RKCert/Research/SDIRKEightArithmeticProportionalRank.lean` independently checks the cleared monic comparison, reciprocal identities, symmetric invariant and quotient scale gate in core Lean. It has no Mathlib/repository imports. It was checked in stock Lean **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1**, all with only the standard `propext`, `Classical.choice`, `Quot.sound` axioms. The resultant, chart ingress, and finite-place logic above are exact source and arithmetic proofs, not claims about kernelized full stage conditions.
