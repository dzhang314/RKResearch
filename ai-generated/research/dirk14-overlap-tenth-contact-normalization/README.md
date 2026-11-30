# Earned contact division for the two physical tenth gates

Use the
[joint scalar-and-causal ninth](../dirk14-eight-old-literal-copy-overlap-nine-scalar/README.md)
and its genuine local moving family. This gives two
necessary and sufficient scalar equations for the
physical tenth **on a stated nonpolar pivot chart**.
The equations do not have spurious zeros at the ordinary
contacts. In the frozen fixture their strict values
rule out a nearby collision limit at the earlier clock
\(u\). There is no width-20 or ordinary order claim.

## Exact removal of earned old contacts

Let the nine earlier normalized reverse labels be
\(Y_0=0,\ Y_1=1,\ Y_2,\ldots,Y_8\), all distinct.
The only nonzero \(g\) is \(g_1=1/6\).
Interpolate the actual five marked coordinate vectors
\(g,h,Yh,Y^2h,Y^3h\) on the nine known sites by
polynomials \(p_i\in P_8\), \(0\le i\le4\).
Set \(c_i=([Y^7]p_i,[Y^8]p_i)\).

Let \(t\) be a putative tenth ordinary label, with
its scalar-prescribed amplitude \(h(t)\).
The actual scalar reads through degree six fix
\[
 \Phi_t(f)=J f(t)+h(t)\{\lambda[f]_3+P(t)[f]_4+
                             C(t)[f]_5+T_6(t)[f]_6\}.
\]
Written on \(P_8\), the only remaining scalar read
freedoms are the coefficients \(\alpha,\beta\) of
\([f]_7,[f]_8\). For a chosen physical self tap \(d\),
the nine earlier taps are uniquely recovered by
the \(P_8\) cardinal basis, subtracting \(d\) times
evaluation at \(t\). Therefore the five original
marked equations are exactly
\[
 c_i\binom{\alpha}{\beta}+d\,\delta_i=\rho_i,
 \quad
 \delta_i=\chi_i(t)-p_i(t),\quad
 \rho_i=h(t)q_i(t)-\Phi_t(p_i).
\]
Here \(\chi_i(t)\) is \(0\) for the \(g\) input and
\(t^j h(t)\) for the four diffuse inputs, and
\(q_i=(1,Q,R,T_2^{\rm m},T_3^{\rm m})\).
Thus both original excess constraints are retained.

For polynomial versions of \(h(t)\), keep the actual
\(X=sY\), degree-five reconstructed \(P_s(X)\) of
the scalar proof, and monic hull \(L_X\) of the seven
assigned off-copy labels. Put
\[
 F(X)=X(X-1)L_X(X)P_s(X),\quad
 M_F(x)=\int_0^1\frac{F(X)-F(x)}{X-x}\,dX,\qquad
 m(t)=M_F(st),\quad n(t)=s^6t\,U(t).
\]
This divided difference is an actual polynomial in
both variables. The physical fourteen-label hull is
\(F\) divided by its leading coefficient. For a
candidate filler \(x=st\), the true scalar formula
\(h=xU/( \gamma \int\Omega/(X-x))\), with
\(\gamma=[X^5]P_s/s^5\), is exactly \(h=n/m\).
The same formula agrees with every assigned amplitude
at \(Y_2,\ldots,Y_8\), and gives zero at \(Y_0=0\).
All these cofactor denominators have strict signs.

Clear both marked columns by \(mU\). They become
polynomials in \(t\), since every true \(T\) ratio has
its known numerator over \(U\). Take the actual two
rows \(g,h\) as the \(2\times2\) pivot of the
\(c_i\)'s and eliminate their two high scalar moments
from the other three rows. Denote this determinant-scaled
projection by \(\Pi\), and its determinant by \(D_*\ne0\).
At each ordinary previous label
\(t\in\{0,Y_2,\ldots,Y_8\}\), the self column is zero
(the stage vector agrees with its own interpolated value).
The projected right side is also zero: it is already
paid by that **original** earlier physical row.
This uses actual weighted amplitude attachment, not
just a clock collision. The marked shared label \(1\)
is not included.

Thus all six projected polynomials divide exactly by
\[
                         H(t)=t\prod_{i=2}^{8}(t-Y_i).
\]
This divisibility is proved by the genuine independent
contact roots above; an interval residual containing zero
does not prove it. Write the resulting three divided rows
as \(\widehat\delta,\widehat\rho\).
On the nonpolar chart with \(H,m,U,D_*\) and the divided
\(Yh\) self coefficient nonzero, the actual diagonal is
\(d=\widehat\rho_{Yh}/\widehat\delta_{Yh}\).
The two degree-normalized original gates are precisely
\[
       \frac{\widehat\rho_i-d\widehat\delta_i}{mUD_*}=0,
                             \qquad i=Y^2h,Y^3h.
\]
No dropped equation can re-enter: solve for \(\alpha,\beta\)
using the stated \(g,h\) pivot, then recover the literal nine
old taps. All row weights remain causal. A solution at a
collision is not promoted to this chart.

## Frozen-fixture and local collision check

The replay individually guards the \(g,h\) minor and the
divided \(Yh\) self pivot, and evaluates both normalized
original gates at all four true quartic filler roles.
They are nonzero already by strict signs. In particular
the small raw apparent fit at the second filler does
not give small simultaneous normalized residuals.
At the old \(u\) contact, evaluating the polynomial
quotient (not dividing by the zero value of \(H\)) gives
approximately \(0.0004370793273573,-0.008159141580789\),
with a live divided pivot. Thus there is an open
neighborhood of this joint-nine fixture and its \(u\)
contact in which a noncoincident tenth of this scalar
amplitude shape cannot satisfy the original equations.
This is by continuity of the exact divided gates in
their strict guards. It is not a global exclusion of
moving heads or other chronological filler roles.

With SymPy and python-flint:

    python3 -B replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS

The immutable joint-nine root, actual old rows and
scalar quadrature come from the stated predecessor.
The independent interval check also recomputes all the
divided polynomial remainders for consistency.
