# The penultimate-only paired coefficient \(\mu=-1\) is impossible

In the real distinct live \(F_8/R_6/S_8\) movable-old splice,
take the truthful old nonendpoint in the **penultimate**
reverse nonendpoint slot. Thus \(r=1-p\), with \(q,p,s\)
the literal last three primal clocks. Retain the original
real dense-five head, six live scalar masses and \(G_5\) values,
and true old plane \(V=\langle S_r,[S_r(Y)(Y-\ell)]'\rangle\),
\(S_r(Y)=Y^2(Y-r)^2\). Signed masses and exterior real clocks
are included.

This excludes the exact physical subcase
\(\mu=g/[kpG(p)]=-1\), with \(G=G_5,\ g=G(1)\).
It does not exclude all regular penultimate-\(r\) geometries
or change an unrestricted real stage bound.

## The actual receiving row and the old coefficient

The true last \(s\) column is silent. The original
[final-mixture result](../erk12-twenty-f8-movable-old-final-mixture/README.md)
gives the actual penultimate and third-last covectors
\[
 Q_p=(R_p-R_s)+\mu(R_1-R_s),\qquad Q_q=R_q-R_s,
 \quad R_yh=I_yh/[yG(y)],\quad R_1h=I_1h/g .
\]
At \(\mu=-1\), this is \(Q_p=R_p-R_1\), required to vanish
on \(H\cap\ker\operatorname{ev}_s\), that is on the true
intersection with \(W_s=X(X-1)(X-s)\mathbb R[X]_{\le2}\).
The other row is required on \(H\cap\ker\operatorname{ev}_{p,s}\).
This is not the previous last-\(r\) singular-pivot veto.
Swapping \(p,s\) would put the same old label last and replace
\(W_s\) by \(W_p\); the corresponding last-pivot coefficient
would then be singular. The two actual contact subspaces have
different evaluations. We keep the original penultimate chronology
and perform its own exact calculation.

Let \(N=N_{\rm num}/d\) be the six-node primal Jacobi
nodal polynomial and \(x=1-\ell\) the first primal clock.
For \(Z=30I_\ell S_r\) the actual barycentric formula is
\[
 k=\frac{N_{\rm num}(1)}
            {p r G(p)N_{\rm num}'(p)}
       \left(-G(p)+\frac{G(x)r^5}{Z}\right).
\]
Here \(Z\ne0\) on the original real clocks: it is
\(\ell^3(6\ell^2-15r\ell+10r^2)\), and the quadratic has
discriminant \(-15r^2<0\). Thus \(\mu=-1\) makes the
original first primal \(x\) satisfy
\[
 N_{\rm num}(1)[-G(p)Z+G(x)r^5]
        +g r N_{\rm num}'(p)Z=0 .
\]
All divisors are the original live/nonendpoint or distinct-node
ones, not nominal coordinate assumptions.

## Small exact projections

Use the real cubic and saturated sextic contact on the three
\(W_s\) coordinates of \(gI_p-pG(p)I_1\). Their harmless
common factor \(p(p-1)\) is divided exactly.
The resulting live head factor has bidegree \((36,12)\) in
\((p,s)\). Separately, the two-row determinant on
\(X(X-1)(X-p)(X-s)\langle1,X\rangle\) and the unused nodal
quartic give the \(q\)-resultant containing a live \((40,20)\)
factor. The numerator for the original \(x\)-coefficient and
the same unused nodal quartic give a live \((48,12)\) factor.
The checker gives the full exact factor products and only drops
factors dividing original nonzero endpoint, node, \(G\) or
Jacobi guards.

Taking the \(p\)-resultant of the head and old coefficient
polynomials has the exact Sylvester degree bound
\(36\cdot12+48\cdot12=1008\) in \(s\). We interpolate the
characteristic-zero determinant by 1009 integer samples
where both \(p\)-degrees are retained, with external exact
checks. The actual degree is 1008. Its primitive factor
is irreducible by residue-degree subset sums at \(13,19,37\);
there is no unresolved exceptional label factor.

## Original third-last failure on the only exact label

At the simple place \((19,s=5)\), the head polynomial
retains \(p\)-degree 36, so the actual \(p\) is integral
at every extension of this place. The old polynomial
happens to reduce to degree 47, which is not used as
an integrality assumption. Their common residue factor
is \(p-12\). The actual Jacobi denominator and all six
distinct nonendpoint \(G\) values are units. The monic
unused primal quartic is
\[
         M(X)=X^4+17X^2+2X+1 \pmod{19}.
\]
The original old coefficient polynomial has gcd \(X+12\)
with this quartic, so one first \(x=7\) remains. But the
**original** \(q\)-determinant of \(R_p-R_1\) and \(R_q-R_s\),
with actual primitive denominators cleared, has gcd 1 with
\(M\). Thus no third-last \(q\) exists over any residue field
extension, regardless of which possible first or second
receiver is chosen.

An embedding at the simple label root extends to every
other algebraic clock; the actual unused clocks are integral
as roots of the unit-guarded monic nodal quartic.
The original polynomial late equation would therefore vanish
at an actual residue \(q\). This contradiction excludes the
complete characteristic-zero subcase, not merely a sample
tableau or the swapped last geometry.

## Replay

    SYMPY_GROUND_TYPES=flint python3 -B verify.py
    sha256sum -c MANIFEST.sha256

The checker uses the sibling third-site source for the
shared exact primitive and resultant helpers. It independently
regenerates all three boundary projections and checks the
true penultimate coefficient and third-last masks. It writes
no coefficient fixture.
