# An exact last-three-clock parameterization of the moved first-eight adjoint gate

This is a small necessary moving geometry restriction for the
[actual first-eight rank-one projection](../erk12-f8-twelve-scalar-grade-six-contact).
It does not use the canonical forward contact values, only
that the three genuine high projections must have rank at
most one. It is distinct from the stronger
[terminal canonical obstruction](../erk12-f8-twelve-scalar-terminal-contact-veto).
The reductions below are equivalent to a particular
five-moment **necessary** system, not to all stage payments.

## Exact weighted row before the last two scalars

Use ten genuinely distinct real nonendpoint scalar clocks,
their actual live bare ratios \(\gamma_i=g_i/g_a\), the
genuine through-five scalar cofactor span \(R P_4\) with
\(R_i=1/\gamma_i\), and the actual pure old correction
\(Z_5\) as in the contact packet. Use the actual physical
reverse clock \(T\). Let \(w,h,k\) be the actual eighth,
ninth and tenth scalar chronology clocks. They are distinct
from each other and both physical endpoints. Write
\(F(T)=(T-h)(T-k)\) and \(K(T)=T(T-1)\).
In particular the products \(E_{10}=F E_8\) and
\(E_8=(T-w)E_7\) use actual initial chronology, not an
ordering of the numerical clock values.

If the actual three projected pairs at the first eight
receivers have rank at most one, there is a nonzero affine
polynomial \(\mu(T)\) killing their two-coordinate directions:
the first-eight leading sum of \(\mu\) times each true
grade-six cofactor is zero. No division by a projective
coordinate is made, and all projected pairs being zero
also implies this necessary condition.
Lower primitives satisfy it automatically from their
degree-at-most-four cofactors. Apply the actual backward
weighted row \(b_i=\gamma_i\mu(T_i)/E_8'(T_i)\), \(i\le8\).
As in the terminal argument, the genuine \(Z_5\) primitive
kills its effective earlier old nonorigin component.
The only earlier scalar output coefficients \(C_i\) are on
the first seven real scalar columns. The true \(R P_4\)
primitives force these seven entries, divided by their
\(\gamma_i\), to annihilate the five moment columns
\(1,T,\ldots,T^4\). Full Vandermonde rank gives exactly
\(C_i=\gamma_i\ell(T_i)/E_7'(T_i)\) for one affine \(\ell\).
There is **no** extra cancellation imposed on the
transmitting origin coefficient.

Use true \(T^j\) for \(j=1,\ldots,5\), which vanish at
the actual origin. Exact scalar cardinality now gives
\[
  \int_0^1 K(T)F(T)
       \left(\frac{\mu(T)T^{j+1}}{j+1}
                    -(T-w)\ell(T)T^j\right)dT=0 .
\]
Indeed the two true leading sums on eight and seven scalar
sites can be embedded in the full ten-site sum by multiplying
by \(F\) and \(F(T)(T-w)\) respectively. The products after
removing \(K\) have degree at most nine. The origins are
the reason that \(j=0\) is not in this list.

## Eliminate the affine line by the actual Jacobi boundary

Put \(P(T)=K(T)F(T)\), \(U(T)=(T-w)\ell(T)\).
By Fubini
\[
     G(T)=\int_T^1 P(s)\mu(s)\,ds-P(T)U(T)
\]
vanishes at one, has degree at most six, and is orthogonal
to \(TP_4\) on \([0,1]\). Thus \(G=c\Psi\) with
\(\Psi=(1-T)J_5(T)\), where \(J_5\) is the genuine
normalized Jacobi polynomial in the terminal proof.
The multiplier \(c\) here is nonzero: otherwise
\(P\mu+(P U)'=0\), and at each simple root
\(r=0,1,h,k\) of \(P\), \(P'(r)U(r)=0\).
A quadratic with those four distinct zeros is zero,
and then \(P\mu=0\) contradicts the nonzero affine line.
This proof does not require an interior \(h\) or \(k\).
Scale \(\mu,U\) by \(1/c\) to make \(G=\Psi\).

At those four roots the differentiated identity now gives
\[
        U(r)=-\Psi'(r)/P'(r) .
\]
A quadratic exists at these four distinct sites exactly when
the leading coefficient of their cubic interpolant vanishes:
\[
                  \sum_{r=0,1,h,k} \frac{\Psi'(r)}{P'(r)^2}=0 .
\]
All denominators are live, since \(h,k\) and \(0,1\)
are distinct. In particular there is no division by
a forward contact, whether or not a forward contact
is on the mesh. The exact symmetric cleared equation
is
\[
\begin{split}
 21(h-1)^2(k-1)^2(h-k)^2-h^2k^2(h-k)^2
  +\Psi'(h)k^2(k-1)^2+\Psi'(k)h^2(h-1)^2=0 .
\end{split}
\]
It is one nonzero polynomial of total degree nine.
The multiplier used is
\((hk(h-1)(k-1)(h-k))^2\), nonzero on this chart.

For each such real \((h,k)\), the uniquely determined
quadratic \(U\) is nonzero, since \(\Psi'(0)=21\).
The actual \(w\) must be one of its at most two distinct
real roots surviving the original nonendpoint and
collision guards. Conversely, for this **moment**
system only, at such an eligible root use
\(\ell=U/(T-w)\) and
\[
               \mu=\frac{-\Psi'-(P U)'}{P}.
\]
The numerator vanishes at each of the four simple roots
of \(P\), so this is an affine polynomial. It cannot
be zero: that would imply \(P U=-\Psi\) by evaluating
the integration constant at one, contrary to
\(\Psi(0)=-1\) and \(P(0)=0\).
Differentiation and value at one recover \(G=\Psi\),
so the five moment payments follow exactly.
This reconstructs both the moving line and its possible
eighth clock without any approximate stage solve.
It does not pay the separate literal donor equations
or the remaining high ordinary order conditions.

~~~sh
set -o pipefail
python3 -B verify.py | cmp - verify.log
sha256sum -c MANIFEST.sha256
~~~
