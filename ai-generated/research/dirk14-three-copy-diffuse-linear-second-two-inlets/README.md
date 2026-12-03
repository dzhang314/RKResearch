# Two scalar-attached diffuse five-row inlets with an initially matched linear height

Both examples use the real eight-old, twelve-new restored three-copy
blueprint. Each has an exact scalar rule through degree thirteen and
**five actual normalized reverse transpose rows**, not a completed
twenty-stage tableau. One example has all fifteen numerical sites
live; the other genuinely erases the fourth proper new weight while
retaining a nonzero actual quadratic response there. No ordinary
order-fourteen or upper-bound claim is made.

The literal old bank is the
[degree-five decoder](../dirk13-two-free-copy-eight-bank/README.md)
at forward copy clocks \(0,1/3,2/3\), with the same actual old
rooted and primitive checks as the
[other rational old-bank fixture](../dirk14-three-copy-diffuse-erased-third-five/README.md).
Only those three old rows have scalar weights. Use \(s=1/10\),
\(Y=X/s\), \(X=1-c\). The proposed new reverse clock list is
\[
   X=0,\ s,\ 2s,\ su,\ sv,\ 1/17,2/17,\ldots,7/17.
\]
The two choices are \((u,v)=(3,3/2)\) and
\((u,v)=(-1/3,1/4)\); in the latter only \(sv\) is erased.

## Exact scalar and raw marked columns

Let \(L\) be the proper new hull including any erased label,
\(B=(X-1)(X-2/3)(X-1/3)\), and use \(G_i=\lambda(X_i)/
[B(X_i)L'(X_i)]\) off zero with a true quadratic \(\lambda\).
The required original live heights \(G_i/w_i\) at \(1,2,u\)
are \(1/6,1/3,u^3/6\). The live \(v=3/2\) also requires
\(g_v=9/40\).

For the all-live case let \(\Omega\) be the hull of all fifteen
distinct numerical sites and
\(M_i=\int_0^1\Omega(X)/(X-X_i)\,dX\).
All scalar weights therefore take the form
\(w_i=(M_i+\eta)/\Omega'(X_i)\), with the common \(\eta\)
leaving all moments through degree thirteen unchanged.
The three coefficients of \(\lambda\) and \(\eta\) are
determined by the four actual linear height equations
\(X_i\lambda(X_i)=g_i(M_i+\eta)\). The linear determinant
and \(\eta\) are nonzero. For erased \(v\), instead take the
integrals of the cardinal polynomials on the fourteen active
numerical sites, and fit \(\lambda\) using the three earlier
live heights. In both attachments the scalar moments all
pass through thirteen, all stipulated live masses are nonzero,
and the scalar degree-fourteen moment fails. Every proper
\(G_i\) is nonzero in each example, and the genuine cardinal
moments \(G\perp BP_7\) pass.

## The first two live heights match \(Y/6\), then really depart

The first nonzero trapezoid acts at \(1\); at \(2\) its actual
deweighted three taps are \(1/2,1,1/2\) at \(0,1,2\).
These two heights equal \(Y/6\), without identifying their
rows or the later profiles. At \(u\) the actual row is the
trapezoid with taps \(u/2,u/2\) at \(0,u\), and its true
height is \(u^3/6\). All three available nonzero-\(G\)
calibrations fix the low functions
\[
 d_3=3Y/2,\qquad
 d_4=9Y^2/5+\frac{3(Y-1)(Y-u)}{5(2-u)},\qquad
 m_0=Y/2,\qquad
 m_1=Y^2/2-\frac{(Y-1)(Y-u)}{2(2-u)} .
\]
The live \(v\) row solves the actual scalar powers through
degree four on its five true live clocks. The erased \(v\)
row instead uses raw taps scaled by its nonzero \(G_v\)
and the earlier donor weights only. Its actual self is zero,
but its earlier taps are not zero. Both cases then verify
every physical action on \(w,wY,\ldots,wY^5,G,YG,Y^2G\)
using their actual fourth and fifth polynomial outputs.
Across the two cases this gives 90 exact raw comparisons.

In each case the higher scalar-six and third-marked actual
prefix outputs extend to targets annihilating \(BP_3\).
These are targets only; the remaining seven rows are not
constructed. The proposed preanchor feature matrix has rank
eleven, and the literal last restoration pivot is nonzero.

## Exact replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
