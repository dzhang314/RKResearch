# No scaled three-copy attachment with only the first nine donors and self

This rules out ordinary order fourteen in the **separate-clean**
version of the scaled two-print 12+8 fold. Retain the actual first
nine half-trapezoid rows, up to nonzero overall old scale
\(\lambda\). Append three actual \(P_5+F_6\)-clean old rows at
unscaled clocks \(t_1,t_2,t_3\) distinct from one another and
from \(0,1\). Each appended row is allowed to use the first
nine old donors and its own self, **not** either of the other
appended rows. Require a live \(P_7+F_6\) old decoder, with
old weights only on the five measured copies. In the same
[two-print fold](../dirk14-degree-seven-nonzero-sixth-order13-cap/README.md)
the eight reverse new clocks start at the literal origin and
have seven distinct proper labels off the measured old hull.
There is no individual-weight sign or liveness assumption.
This cap does not apply to earlier-clean donor taps or establish
an unrestricted width-twenty lower bound.

## From original order to two common print ratios

The same actual rooted transfers and first-nine rank checks from
the [unscaled moving cap](../dirk14-degree-seven-nonzero-sixth-moving-unscaled-order14-cap/README.md)
apply under nonzero scale. In particular order 14 forces
\(D_1=0\) and \(D_2\) a nonzero seven-site cofactor: use
\(BP_6\subseteq Z_{12}\), \(BP_5\subseteq Z_{11}\), the first
new origin, and the true first live proper row. Both actual
size-eight discrepancies
\(\rho_6=Ac^6-c^7/7\) and \(A(c^3h)\) then have proper new
residuals in \(BP_2\), by their original pads through \(X^3\).
Their full measured values consequently agree with two
polynomials of degree at most seven except possibly on the
new origin. Each polynomial has vanishing moments through
\(X,\ldots,X^6\), since those powers hide the origin and the
original weighted scalar rule is exact through degree thirteen.
Each vanishes at the inherited \(c=0\) row, that is \(X=1\).

Factoring \(X-1\) and using orthogonality for the positive
weight \(X(1-X)\) shows that each polynomial is a multiple
of \((X-1)J_6(X)\), where \(J_6\) is the primitive shifted
Jacobi polynomial of degree six with parameters \((1,1)\).
The marked eighth print is nonzero on every appended proper
old row: its literal formula is given below, and its
denominator is live by the original low-feature polar test.
Thus its multiple is nonzero. The inherited pure row at
\(c=\lambda\) still has zero marked print, so
\(a=1-\lambda\ne1\) must satisfy \(J_6(a)=0\).

In unscaled coordinates write \(C(t)=35t^3-60t^2+30t-4\),
\(V(t)=23t^2-38t+16\) and
\(U(t)=1575t^4-3960t^3+3418t^2-1108t+80\).
The literal square read of each independent appended row has
marked print \(2t^3(t-1)^3V(t)/(2835 C(t))\), and its
sixth-to-marked print ratio is \((3/4)U(t)/V(t)\).
These are the original causal formulas checked in the
predecessor and re-bound in this replay. At all three actual
proper clocks \(C\ne0\) from the undivided low-feature gcd,
and \(V>0\) from its quadratic square identity.
No division by the possibly zero sixth print is made.

The three ratios \(U(t_i)/V(t_i)\) must agree. Also the
ratio of the marked print to its Jacobi evaluation must agree
at all three clocks. With \(\lambda=1-a\) define
\[
 H(t)=J_6(1-(1-a)t)/(t-1)\pmod{J_6(a)},\quad
 D(t)=C(t)H(t),\quad N(t)=t^2(t-1)^2V(t).
\]
The division here means a polynomial quotient: the literal
remainder at \(t=1\) is \(J_6(a)\). The marked print is
nonzero, so the Jacobi evaluation and \(D(t_i)\) are live.
After cancelling the fixed nonzero scale factors, the second
common ratio is exactly \(N(t_i)/D(t_i)\).

## Exact simultaneous fibre obstruction

Fix one actual clock \(t=t_i\) and let \(u\) represent the
other two. They must be distinct common roots of the two
divided-difference polynomials
\[
 F(t,u)=\frac{U(t)V(u)-V(t)U(u)}{u-t},
 \qquad G(t,u)=\frac{N(t)D(u)-D(t)N(u)}{u-t}.
\]
Both divisions are polynomial identities. The first has
degree three in \(u\) at every actual pivot because \(V(t)\ne0\).
Take the pseudo-remainder \(R\) of \(G\) by \(F\) in \(u\);
its degree is at most two. If it vanishes identically after
specialization, the next pseudo-remainder, of \(F\) by \(R\)
with the fixed padded degree two, is zero. Otherwise two
distinct common roots force \(R\) quadratic there, and both
roots also annihilate that next pseudo-remainder, of degree
at most one. In either case its two coefficients must vanish
at the actual \(t\). These implications follow by multiplying
leading coefficients during division, not inverting them.

The two coefficients have the exact common factor
\(C(t)V(t)^7\) in \(\mathbb Q[a]/(J_6(a))[t]\).
Both remaining polynomials have \(t\)-degree 21. Modulo
31 the polynomial \(J_6(a)\) is irreducible of degree six,
with unit leading coefficient. All original arithmetic and
both exact quotients are defined at 31, and their degrees
are preserved. Their gcd in the resulting residue field is
1. Equivalently their degree-21 Sylvester determinant is
nonzero modulo 31, so that determinant is nonzero over the
characteristic-zero Jacobi field as well. This rules out
all six real embeddings and all actually admissible pivot
clocks, including a zero sixth amplitude. It is not a claim
about roots from testing only residue-field points.

With an earlier-clean donor tap the raw action acquires a new
two-component correction. The common-fibre premise would then
be false; this defined architecture must not be extended to
that case.

## Exact replay

The sole executable predecessor is the published actual unscaled
clean-row solver. No real numeric solver is used in this cap.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
