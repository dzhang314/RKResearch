# The physical old sigma-center fibre is closed

> **Withdrawn as a Runge–Kutta exclusion:** This computation uses a historical projected equation that is not a necessary order condition. See the [correction](../erk12-f11-four-bad-old-root-erratum/README.md).

In the
[necessary old-site rank-drop event](../erk12-f11-four-bad-old-root-alignment)
for the guarded movable four-bad F11 attachment with eight
distinct, live, off-evaluation raw rows, assume that the
actual second cofactor root is the old **sigma** site scaled
to the Jacobi center \(1/2\).
Thus \(\rho=1/(2\sigma)\) for the common dilation. **This
physical placement cannot occur at order twelve.**
This packet is independent of the old-horizon center
placement, and covers neither the other center placements
nor the four noncentral Jacobi nodes. No unrestricted
nineteen-stage claim is made.

Retain the exact \(\Theta,h_A,h_B,\sigma\) formulas of
the projected head. Write \(z=1/2\), \(U_z=J_5/(X-z)\)
and \(U_0(X)=U_z(\rho X)\).
The true physical alignment of the two old modes says
that \(V_h(s)/U_0(s)\) is affine at \(s=1,\sigma,x\),
for \(V_h(X)=I_Xh/X\), \(h=h_A,h_B\).
Indeed these three actual primitive response rows are
\(\rho I_s h\) in the old contrast coordinates, with
physical clock \(\rho s\). The physical fourth row can
also read \(\kappa q_x\); it is not used in the first
three equations. The actual guard is \(U_0(s)\ne0\)
for all four bad sites, because the two actual responses
cannot both vanish there.

For each mode, the original affine equation at \(X=x\)
has polynomial
\[
 (\sigma-1)V_h(X)U_0(1)U_0(\sigma)
   -U_0(X)\{(\sigma-X)V_h(1)U_0(\sigma)
                       +(X-1)V_h(\sigma)U_0(1)\}.
\]
Remove its two **known** factors \((X-1)(X-\sigma)\),
both distinct from the physical \(x\), getting two
cubics \(F_A,F_B\). The exact resultant over
\(\mathbb Q(\Theta)\) has irreducible numerator factors
of degrees and multiplicities \(2^6,4^3,28^3,141\).
Both of the first two force the old clock collision
\(\sigma=1\); the degree-28 factor forces
\(U_z(\rho)=0\) at the physical old horizon, an original
nonzero-response guard. They are not numerical root
filters. Any actual solution must use the last factor.

The exact two Euclidean division identities of the cubics
give remainders of degrees two and one. In the explicitly
checked place of the irreducible degree-141 field (prime
101, residue \(\Theta=40\)), all original and quotient
coefficients and both remainder coefficients are integral,
and the relevant leading terms are nonzero.
The primitive polynomial has leading coefficient a unit
at 101 and evaluates to zero at 40. Thus localization at
the verified denominators gives a legitimate reduction to
\(\mathbb F_{101}\). This proves that the guarded rational
operations are defined in the characteristic-zero field
and at **all** complex embeddings of that factor. The
linear remainder therefore determines the actual \(x\).

Let \(L_2=(X-\rho)(X-\rho x)\).
The actual center Radau relation, of weight \(X\)
and weight \(64/525\) at \(z\), is
\(\int X(X-\rho y)L_2=(64/525)(z-\rho y)L_2(z)\).
Its affine coefficient in \(\rho y\), up to sign, is
\(\int X L_2-(64/525)L_2(z)\), with residue \(85\).
Hence the coefficient is not zero in the number field,
and the exact same \(y\) is forced.
The genuine combination \(h_B(x)h_A-h_A(x)h_B\)
vanishes at the old \(x\), so its actual response
in the last old row cannot be changed by \(\kappa q_x\).
Its final affine read would force
\[
                    h_B(x)F_A(y)-h_A(x)F_B(y)=0 .
\]
At the specified place the forced \(x,y\) reduce to
\(67,46\), respectively, and this original cut has
residue \(15\ne0\).
It is therefore nonzero in the characteristic-zero
field, excluding every root of the irreducible factor
in that exact placement. This uses the residue only
to prove a field element nonzero; it is not a claim
that an arbitrary real candidate must choose a particular
modulo-101 root.

## Replay

Python 3, SymPy, python-flint. Set RK_RESEARCH_DIR for
out-of-tree replay. Original head and necessary-condition
sources are pinned. The replay checks independent exact
irreducible factorizations, multiplication, guard divisibility,
Euclidean identities and all coefficient denominators.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log
