# First possible unequal proper return in the diffuse three-mark block

This is a local theorem about actual lower triangular reverse
rows. It proves that a first proper return with a genuinely
different marked height needs at least **five previously
represented numerical labels**, including zero. It gives six
literal rows attaining that timing with all 54 original signed
scalar and marked comparisons. This is not a scalar quadrature
attachment, a seventh row, or an ordinary order claim.

## Original reads and a first unequal return

Use the normalized clock \(Y\) and \(Jf(Y)=\int_0^Y f(t)\,dt\).
Each actual weight is live for this normalization; the proof
below concerns the literal normalized lower triangular matrix
\(\widehat A\), not a pooled similarity. At origin take \(g=0\).
Retain the six scalar reads
\(\widehat A f=Jf+g\mathcal P(f)\) for \(f\in P_5\), with a
fixed linear polynomial map \(\mathcal P\), and the three marked
reads
\[
 \widehat A(Y^j g)=g T_j,\qquad j=0,1,2 .
\]
Assume \(\mathcal P(1)=\mathcal P(Y)=0,\ \mathcal P(Y^2)=1\).
The construction uses
\(\mathcal P(Y^3)\in P_1,\ \mathcal P(Y^4)\in P_2,\
\mathcal P(Y^5)\in P_3\), and \(T_0,T_1,T_2\) of degrees
at most \(1,2,3\). This is the low read budget for the
[rank-four three-copy route](../dirk14-three-copy-one-repeat-pre-anchor-rank/README.md)
with constant or affine cofactor; it is not an assumption
that any of the global high tests already hold.

Let \(y\ne0\) be a repeated proper clock and suppose the new
height \(g_{\rm new}\) differs from its earlier value \(g_y\).
Before this return assume every earlier copy at each numerical
label has the same height at that label, including the zero
height at any origin. Let \(F_d\) be the monic hull of the
\(d\) numerical labels already present, including \(0,y\).
All earlier and current scalar inputs \(F_d q\) for
\(q\in P_{5-d}\) vanish on their actual available coordinates.
Subtract the two literal scalar equations at \(y\). The nonzero
height difference forces \(\mathcal P(F_d q)(y)=0\) and then
\[
                            J(F_d q)(y)=0.                 \tag{1}
\]
No raw tap or pooled weight was canceled.

Let \(r\in P_{d-1}\) be the scalar interpolation of the actual
earlier height. If \(d\le5\), put \(r_j=(Y^jr)\bmod F_d\).
The earlier actual row at \(y\) sees exactly the inputs \(r_j\),
so \(g_y(T_j-\mathcal P(r_j))(y)=Jr_j(y)\). At the new row
the difference between the original marked input and \(r_j\)
is only the self coordinate, with value \(y^j(g_{\rm new}-g_y)\).
For actual self \(d_{\rm self}\), subtraction therefore gives
\[
 d_{\rm self}\,y^j=(T_j-\mathcal P(r_j))(y),\qquad j=0,1,2. \tag{2}
\]
In particular \(Jr_j(y)=y^j Jr(y)\). This necessary identity
also holds if \(g_y=0\); no division by the old height is used.

## Why the first four numerical labels do not suffice

Write \(F_d=Y(Y-y)R\), \(R\) monic of degree \(d-2\).
If \(d\le3\), the choice \(q=R\) in (1) contradicts the
strict one-sign square integral between \(0\) and \(y\).
This argument applies after a change of variable \(Y=y t\)
whether \(y\) is positive or negative.

If \(d=4\), (1) gives the two orthogonalities against \(1,Y\)
for \(R\) in the density \(Y(y-Y)\) on those same scaled
clocks. The two other proper roots are precisely the two
distinct interior roots of \(Y^2-yY+y^2/5\). Use (2) for
\(j=1,2\). The quotient terms in reducing \(Y^j r\) modulo
\(F_4\) have degree at most one and disappear by (1).
Consequently \(r/Y\) is also orthogonal to \(1,Y\) for that
density. Hence \(r/Y\) is proportional to \(R\), so both other
proper labels have zero height.

The first proper label in a causal row sees only zero and
itself, even with preceding flat zero copies. Its constant
and linear scalar reads give total self-label tap \(y_1/2\);
its quadratic read gives \(g(y_1)=y_1^3/6\ne0\).
Thus in this case the first proper must be \(y\).
At the next fresh proper label \(u\) with zero height, the
input \(Y(Y-y)(Y-u)\) is identically zero on its actual
donors. Its pure primitive at \(u\) is \(u^3(2y-u)/12\),
which forces \(u=2y\), not an interior label. This proves
nonexistence for \(d=4\).

## The exact five-label return criterion

Now suppose five numerical labels are already present.
Write \(F_5=Y(Y-y)R_3\), \(r=Yp_3\), and \(a_4=[Y^4]r\).
In this case (1) and the consequences of (2) become
\[
 \int_0^y Y(y-Y)R_3(Y)\,dY=0,\qquad
 p_3-a_4R_3\in
       \mathbb R\,(Y^2-yY+y^2/5).                           \tag{3}
\]
Indeed from \(Yr\bmod F_5\) one obtains the zero constant
moment of \(p_3\) because \(JF_5(y)=0\). For \(Y^2r\bmod F_5\)
the quotient is affine with leading coefficient \(a_4\), so
its remaining condition is the first moment of \(p_3-a_4R_3\).
The latter has degree at most two. Orthogonality for the
positive weight after scaling gives precisely (3).

Conversely, if those first-five reads are already paid and
\(g_y\ne0\), (3) makes every changed height at \(y\) feasible
for the original local reads. The scalar square on the five
distinct numerical sites uniquely gives totals for degrees
zero through four. The scalar \(F_5\) test holds because
\(JF_5(y)=0\) and the earlier live-height test gives
\(\mathcal P(F_5)(y)=0\). Split the numerical \(y\) total
between the earlier \(y\) coordinate and the actual self,
assigning the self \(d_{\rm self}=Jr(y)/g_y\). Formula (3)
implies \(Jr_j(y)=y^j Jr(y)\), so (2) verifies all three
marked reads on these actual taps. This is a literal row
construction, not an identification of the two physical
rows. If \(g_y=0\), the undivided conditions
\(\mathcal P(F_5)(y)=0\) and (2) themselves are needed for
this converse.

## Exact attaining fixture

Take the initial chronological clocks
\[
   0,\quad \tfrac12,\quad \tfrac12-\tfrac{\sqrt{165}}{30},
       \quad \tfrac12+\tfrac{\sqrt{165}}{30},\quad 1 .
\]
On the first four put
\(r_*=\alpha Y e\), \(e=Y^2-Y+1/5,\ \alpha=-5/6\).
The first proper height is then the true \(1/48\).
For \(\ell=1/24,\ k=\alpha/4\) the exact donor hull \(F_4\)
satisfies \(Jr_*=\ell r_*+kF_4\). Equivalently the three
proper clocks are the roots of
\((2Y-1)(15Y^2-15Y+1)\). The original scalar squares give the
first four literal rows and fix \(\mathcal P(Y^3)\),
\(\mathcal P(Y^4)\); the first mark is
\(T_0=\ell+\mathcal P(r_*)\), and \(T_1\in P_2\) is fitted
on those three proper rows.

The separated fifth at \(1\) has self zero and
\(g_5=Jr_*(1)/\ell=-1/3\). Here is why its scalar-four and
second-mark tests follow from the actual earlier equations.
On the three proper roots the ratio \(J^2r_*/r_*\) is
\((Y-1)(Y/10-\ell/5)\): multiply the required identity by
\(60e\) and use
\[
 Y^2(3Y-2)+12\bigl(Jr_*/(\alpha Y)-\ell e\bigr)
                         =(6Y-12\ell)e .
\]
Since \(J^2r_*=\ell Jr_*+kJF_4\), fitting at those roots gives
\(\mathcal P(F_4)(1)=\ell^2/k\) and
\(JF_4(1)=-g_5\ell^2/k\). This earns the missing scalar
comparison on the actual first-four donor square. For
\(r_1^*=(Yr_*)\bmod F_4=Yr_*-\alpha F_4\),
\[
    Jr_1^*=(Y-\ell)Jr_*-\tfrac54\alpha JF_4 .
\]
On the earlier three proper sites this transfers to the
polynomials \(T_1-\mathcal P(r_1^*)\),
\((Y-\ell)\ell+(5/4)\alpha\mathcal P(F_4)\), both of degree
at most two. Evaluate at \(1\) to get the actual second mark.
The first follows directly from \(Jr_*(1)=g_5\ell\).

The four proper fifth-prefix values now fit \(\mathcal P(Y^5)\)
and \(T_2\) with degree at most three. The height interpolation
on the first five is \(r=Jr_*/\ell\), with
\(r-r_*=(k/\ell)F_4\) and \(JF_5(1)=0\). This gives (3) since
\(r/Y-(k/\ell)R_3=\alpha e\). Also \(Jr(1)=0\).
Take the sixth at the same clock \(1\) with true height
\(g_6=1/3\) and true self zero as provided by (2). The two
actual rows differ already on \(Y^2\). For a signed weighted
check take the earlier and later shares \(1/4,3/4\), giving
pooled scalar weight \(1\) and pooled marked weight \(1/6\).
These local weights do not assert global quadrature.

The replay works exactly over \(\mathbb Q(\sqrt{165})\);
all proper height and physical pivot guards and the full
54 original weighted comparisons pass. It does not evaluate
a formal polynomial profile in place of either physical row.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
