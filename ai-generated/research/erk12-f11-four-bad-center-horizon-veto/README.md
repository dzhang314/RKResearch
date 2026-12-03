# The physical old-horizon 1/2 fibre of the four-bad F11 chart is closed

> **Withdrawn as a Runge–Kutta exclusion:** This computation uses a historical projected equation that is not a necessary order condition. See the [correction](../erk12-f11-four-bad-old-root-erratum/README.md).

This is a specific real exclusion in the
[four-bad old-site rank-drop problem](../erk12-f11-four-bad-old-root-alignment).
It concerns the guarded movable projected \(D_9\)
head on which the four bad sites before common dilation
are \(1,\sigma,x,y\). The only case here is when the
second root of the actual marked cofactor is the bad
**old horizon** \(1\) after scaling to the center \(1/2\),
so the physical dilation is \(1/2\).
All eight raw clocks are assumed distinct, live and off
the five old evaluations. Other old placements of the
center and the other four Jacobi roots are separate
cases. This is not a global stage-count theorem.

## 1. Original three-site gates, with just the physical factors removed

Use the original \(\Theta,\sigma,h_A,h_B\) formulas of the
[projected dense-six head](../erk12-f11-real-dense-six-three-contacts).
For the center \(z=1/2\), put \(U_z=J_5/(X-z)\),
with \(J_5\) monic for weight \(X(1-X)\), and
\(U_0(X)=U_z(X/2)\).
The necessary bad-old alignment proves that for each actual
mode its response divided by \(-sU_z(s)\) is affine in
the physical old clock \(s\).
For the first three sites \(1,\sigma,x\) before scale,
their response in either original mode \(h=h_A,h_B\)
is exactly \(\rho I_s h\), \(\rho=1/2\):
the projected \(D_9\) primitive is literal there before
correction, including the new row at \(x\).
Thus the irrelevant common sign may be removed and
\[
       V_h(X)=\frac{I_X h}{X},\qquad
       V_h(s)/U_0(s)
\]
must be affine in \(s=1,\sigma,x\). The two original
columns \(h_A,h_B\) span the physical two-mode frame.
The guarded actual conditions include \(\sigma\ne1\)
and \(U_0(1)U_0(\sigma)U_0(x)U_0(y)\ne0\),
since no aligned bad response is zero.
Before substituting \(x\), the two exact polynomials are
\[
 (\sigma-1) V_h(X) U_0(1)U_0(\sigma)
 - U_0(X)\bigl[(\sigma-X)V_h(1)U_0(\sigma)
                         +(X-1)V_h(\sigma)U_0(1)\bigr].
\]
They vanish formally at \(1,\sigma\). Divide the **known**
factors \((X-1)(X-\sigma)\) to obtain cubics \(F_A,F_B\).
The physical \(x\) differs from both. Thus the cubics
must vanish at a common finite \(x\), even if one
specialized leading coefficient were zero.

Over the exact rational function field of \(\Theta\),
the resultant has numerator and denominator degree 222.
The characteristic-zero irreducible numerator factors
have degrees and multiplicities \(2^6,4^3,28^3,114\).
The independent replay factors the primitive integer
polynomial directly in FLINT and checks exact multiplication
and a separate rational factorization. The degree-2 and
degree-4 factors each force the original \(\sigma=1\).
The degree-28 factor forces \(U_z(\rho\sigma)=0\).
These are actual forbidden clock or physical response guards,
not divisions by omitted residuals. Only the irreducible
degree-114 factor remains.

## 2. Exact characteristic-zero transfer and the original fourth cut

The literal Euclidean division identities for the two
cubics over \(\mathbb Q(\Theta)\) give remainders of degree
two and one. For the remaining irreducible factor,
the reference replay verifies all original and both
quotient/remainder coefficients are integral at the
explicit residue place \(101,\Theta=33\), and the used
leading coefficients are nonzero at that place.
In detail the primitive degree-114 polynomial has unit
leading coefficient modulo 101 and vanishes at 33.
All rational coefficient denominators and every
polynomial denominator in \(\Theta\) used at this place
evaluate to units there, as recorded by exact iteration
through the source polynomials. Thus the local reduction
is defined. In particular those denominators and the
used leading coefficients are nonzero as elements of
the characteristic-zero field of the irreducible factor;
the Euclidean identities transfer to **every** actual
root of that factor. They force \(x\) by the actual
linear remainder. This is not a presumption that a real
candidate itself reduces to a selected root modulo 101.

With \(z=\rho=1/2\), put
\(L_2=(X-\rho\sigma)(X-\rho x)\).
The actual Radau weight at the center is \(64/525\).
The extra real moment
\(\int X (X-\rho y)L_2=W_z (z-\rho y)L_2(z)\)
is affine in \(y\). Its coefficient, before the nonzero
\(\rho\), is
\[
          A=\int X L_2-W_z L_2(z).
\]
It is nonzero in the same degree-114 field: the checked
residue is \(22\).
Thus the coefficient-zero alternative is excluded for
this factor, not silently removed, and \(y\) is fixed
by the exact affine equation.

At the last literal old row, the extra physical tap
is \(\kappa q_x\). The original combination
\(h_B(x)h_A-h_A(x)h_B\) vanishes at \(x\), so its
actual \(y\)-response is **unchanged** by that tap.
Consequently the remaining signed affine evaluation
condition entails
\[
                  h_B(x) F_A(y)-h_A(x)F_B(y)=0 .
\]
As \(y\) is distinct from \(1,\sigma\), using the already
divided polynomials here is exact. In the good residue
place, the originally constructed \(x,y\) are \(37,97\),
both legal for this evaluation, and the last displayed
value is \(10\ne0\) in \(\mathbb F_{101}\).
This proves it is nonzero in the characteristic-zero
field. Because the factor is irreducible, none of its
roots can meet the original fourth cut. It would not
suffice merely to observe a near-zero or to find no
real candidate numerically.

## Replay

Python 3, SymPy and python-flint are required.
Set RK_RESEARCH_DIR for an out-of-tree replay.
The original head and the necessary old-alignment
theorem are pinned.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
