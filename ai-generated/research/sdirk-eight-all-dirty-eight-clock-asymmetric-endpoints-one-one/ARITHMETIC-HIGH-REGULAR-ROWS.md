# The actual graph, scale, and trace on the regular high affine line

**Result (2026-11-28).** In the [high singular arithmetic chart](ARITHMETIC-HIGH-AFFINE-LINE.md), the genuine \(B_h\ne0\) affine line \(A_h+hB_h=0\) can be combined with the original graph, exact rank-two scale and normalized trace while retaining a single common reciprocal orientation. The necessary rows admit a paired pseudo-reduction to \(h\)-degree at most five without dropping a possible leading loss. This packet establishes the algebraic ingress for an exact remaining projection, not exclusion of regular points.

## Original physical equations

The genuine pure fit has rank two with independent quadratic \(T,R\) and distinct axes. Denote the exact linear/quadratic pivot by \(K=T_1R_2-T_2R_1\ne0\). The four coefficient numerators \(a,b,c,d\) for \(\Phi,\Psi\) in the \((T,R)\) basis all use this one denominator \(K\), so the actual pure read \(\Psi=\lambda\Phi-JT+J\lambda R\) implies
\[
  KJ=\lambda a-c,\qquad a\lambda^2+(b-c)\lambda-d=0 .
\]
Here \(J\) is the actual quartic scale, not the affine line coefficient \(B_h\).

Let \(N=(L_3-fL_4)/D\) on the ordinary graph, \(D=(t-a_0)(t-d_{\rm other})\), \(x=a_0+u,\ z=a_0+2u\), with \(a_0=-h\) the doubled first label. For each actual reflected A2/A3 role, take the correct singleton \(y\) and its reflected residual \(r_y\) and put
\[
 \bar M=\operatorname{interp}_{b_0,y}\bigl(2N(b_0),\,N(y)/r_y\bigr),\qquad
 \ell_D=N(x),\quad \ell_N=g_x\bar M(x)=\lambda\ell_D .
\]
Here \(b_0=h\). The first original row is the graph at \(z\), \(g_z\bar M(z)\ell_D-\ell_N N(z)=0\). The second is the genuine rank-two scale
\[
 a\ell_N^2+(b-c)\ell_N\ell_D-d\ell_D^2=0.
\]
For the third row, write \(\mathrm{tr}\) for the original normalized linear trace on \((\bar D_3,\bar A_2)\), which acts on \(\bar A_2=\lambda\Phi-JT\), \(\bar D_3=f\bar A_2+D\bar M\). Put \(F=\mathrm{tr}(f\Phi,\Phi)\), \(G=\mathrm{tr}(fT,T)\), \(H=\mathrm{tr}(D\bar M,0)\). Since \(\ell_DKJ=\ell_N a-\ell_D c\), the true trace after clearing the actual minors is
\[
  K(\ell_N F+\ell_D H)-(\ell_N a-\ell_D c)G=0.
\]
No \(J\)-coefficient is divided out. The replay verifies every rational denominator involves only known true paid guards. It also records the genuine nonzero clearings of the actual \(J\) and the two distinct doubled residual guards. The choice of \(y,d_{\rm other}\) is the literal reflected A2 or A3 placement, not an interchangeable pair.

## Same reciprocal orientation, rank-safe reductions

The three guarded row numerators for each actual role are polynomials in \(h,r,s\). Put \(p=r+s,\ q=rs,\ \delta=r-s\). For each row \(C(h,r,s)\), use the exact symmetric half-sum and the divided antisymmetric half-difference to write
\[
  C(h,r,s)=E(h,p,q)+\delta O(h,p,q)
\]
with \(E,O\) symmetric polynomial coefficients, and \(\delta^2=p^2-4q\). The replay verifies this exact reconstructed polynomial identity for **each** original row. The physical A2/A3 order is not discarded: the same actual \(\delta\) must satisfy all three rows. In particular we can require the mixed conditions
\[
 E_i O_j-E_j O_i=0,\qquad
 E_iE_j-(p^2-4q)O_i O_j=0
\]
as well as the individual norms. Using only the norms would allow two different reciprocal assignments; none of these equations requires the odd coefficient to be nonzero.

The original row degrees in \((h,r,s)\) are:

| Role | Graph | Scale | Trace |
|---|---|---|---|
| A2 | \((19,5,11)\) | \((25,12,19)\) | \((25,9,14)\) |
| A3 | \((19,5,8)\) | \((25,12,16)\) | \((25,9,14)\) |

To avoid raising the affine-line polynomials to exponent 19 or 25, keep both folded pure sextics \(U,V\). One has full actual degree six by the simultaneous leading-loss exclusion. Reduce each pair \((E,O)\) with either sextic using the **same** nominal \(h\)-degree in each pseudo-step. For a divisor \(X\) of nominal degree six with leading coefficient \(L\), at current degree \(j\ge6\) multiply both parts by \(L\) and subtract the corresponding top coefficient times \(h^{j-6}X\). Clearing degree at each step then gives a pair \((E',O')\) of degree at most five with
\[
 E'+\delta O'=L^{n-5}(E+\delta O)\pmod{X},
\]
where \(n\) is the original common nominal degree in \(h\). At an actual root of \(X\), the right side vanishes without assuming \(L\ne0\). Keep both families of reductions; if one leading coefficient vanishes the other has a nonzero multiplier. The replay verifies the paired arithmetic by independent exact specializations. It keeps the multiple of each part identical even when their intermediate degrees differ.

For the eligible family, substitute the genuine \(h=-A_h/B_h\) and clear the common \(B_h^5\). That produces the compact necessary h-free same-orientation norms and mixed tests on the remaining \(W(p,q)=0\) curve. The \(B_h=0\) branch is not handled by this computation. A unit of a residue specialization is not used to conclude every regular point yields the same orientation or that the curve has no actual points.

## Replay and native scope

Python 3, SymPy 1.14 and python-flint 0.8:

    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python arithmetic_high_regular.py all

The core-only source `../../lean/RKCert/Research/SDIRKEightArithmeticHighRegular.lean` checks the homogeneous trace, the same-orientation norm and mixed identities, and the paired pseudo-step. It passed stock Lean **4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1** with only standard axioms. The pure point equations and physical ingress are checked by exact source algebra and replay. No regular high point exclusion or stage-bound claim is made.
