# Width 25: the original codimension-two reflected band cannot have fit rank one

Let \(K\) be a field with \(16!\ne0\) and suppose a strict explicit
width-25 tableau has ordinary order sixteen. Grades are rooted size
minus one. With \(o,t\) the first and last physical rows, set
\[
 c=A\mathbf1,\qquad y=1-c,\qquad N=A^T,\qquad
 d=2N(yb)-y^2b,\qquad S=\{y_i:d_i\ne0\}.
\]
Assume the following **original**, unprojected hypotheses:
\[
 b_t\ne0,\;\ c_t=1,\;\ d_t=0,\;\ |S|\ge8,\qquad
 E_8^\perp=d\,K[X]_{\le5}(y),\qquad
 \dim E_8=\dim E_7+2 .
\]
The actual fifth-grade fit map sends each \(w\in F_5\) to its
original polynomials \(Q,P\) satisfying \(dw=dQ(y)\),
\(ybw=dP(y)\), with degrees at most five and four. Assume its
image has rank one. This chart is impossible in **every** paid
field. This is a written scoped exclusion, not the general
width-25 exclusion or a new numerical stage floor. Neither
the rank-zero case nor the complementary band or rank steps
are addressed here.

## 1. Original ingress and four existing scalar cases

The actual fit derivation in §3 of the
[field-paid physical ingress](../erk16-paid-physical-weak-ingress/README.md)
only uses the original full annihilator, the eight seed clocks
and the paid products, and is independent of the total width.
The same holds for its contrast moments. Choose a nonzero
pair, with \(Q\ne0\), and write \(V=ybQ(y)-dP(y)\).
Every nonzero physical \(V_i\) has \(d_i=0,\ y_i b_i\ne0\),
\(Q(y_i)\ne0\). In particular it is neither a seed nor blind
nor the terminal. The paid Cauchy argument in §4 of the
[reflected fit reduction](../erk16-paid-reflected-rank-small-band-jacobi/README.md)
gives at least three distinct numerical contrast labels.

Let \(T\) be the physical seed set, \(m=|T|\). Let
\(G=\{i\notin\{o,t\}:d_i=0,\ y_i b_i=0\}\), and let
\(\mathcal H\) be the columns supported on \(G\cup\{t\}\)
with zero \(b\)-mass. Since \(b_t\ne0\), restriction to \(G\)
is an isomorphism, so \(h=\dim\mathcal H=|G|\). The kernel
of the fit on \(F_5\) is \(F_5\cap\mathcal H\): a zero
fit kills every seed coordinate, kills every \(yb\ne0\)
unseeded coordinate by the second fit, and is pure at the
physical origin and for the mass. The converse follows from
the support of \(\mathcal H\) and \(d_t=y_t=0\).
The [paid fifth-grade theorem](../erk-native-paid-fifth-surplus/README.md)
gives \(f_5\ge5\), so \(h\ge4\).

We have \(m\ge15\). This is direct when \(|S|\ge15\);
otherwise the original signed \(d\) moments through degree
thirteen isolate each occupied seed label by a Lagrange
factor of degree at most thirteen. Its pooled seed mass
vanishes at paid size \(13+3=16\), so each such label
has at least two physical seed rows, hence \(m\ge16\).
Counting disjoint seed, blind, contrast and terminal sets gives
\[
                   m+h+|\operatorname{supp}V|+1\le25,
             \qquad |\operatorname{supp}V|\le5 .
\]

Sections 2–5 of the
[physical quotient/grid proof](../erk16-paid-reflected-rank-one-quotient-grid/README.md)
apply with no change. The two-dimensional quotient is a
hypothesis here, so its width-24 rank census is not used.
Explicitly \(dy^6\) kills \(E_7\) at size sixteen but not \(E_8\);
it gives a line in \(E_8/E_7\) spanned by \(e_t\), which is
in \(E_8\) and outside \(E_7\) by the paid endpoint argument.
Thus \(e_i-\lambda_i e_t\in E_7\) for every \(d_i=0\).
For each \(f\in F_7\), the original pairing with \(E_8\)
kills \(b_i f_i\) at every such \(i\), including \(t\).
It is a genuinely paid \(7+8+1=16\) product.

That same quotient improves the actual reverse port to give
the last two unmasked and the previous different masked test:
\[
     \int_0^a YQ(Y)\,dY=0,\quad
     \int_0^a Y^2Q(Y)\,dY=0,\quad
     \int_0^b Y(Y-a)Q(Y)\,dY=0.                               \tag{1}
\]
Here \(a\) is the latest true physical contrast clock and \(b\)
the latest different one; the multiplier kills every later
repeat of \(a\). Also every nonorigin live zero-seed, nonunit
row occurs at a root of the fixed degree-seven Jacobi polynomial
\(D\) used in that proof, so in particular all nonorigin
contrast clocks do. The origin is not both zero-seed and
weight-zero, by the same quotient and eight reflected Cauchy
tests. If it is not in contrast, \(Q(1)=0\): at a seed origin
use its pure value zero, otherwise use \(b_o\ne0\) and its true
zero contrast at \(y_o=1\). Neither 0 nor 1 is a root of \(D\).

For a set \(M\) of \(v=3,4,5\) distinct numerical contrast clocks,
its monic hull \(Z=\prod_{a\in M}(X-a)\) kills every physical
entry of \(V\). The true moments with multipliers \(ZX^j\),
\(0\le j\le9-v\), vanish, so
\[
                      \int_0^1 XQ(X)Z(X)X^j\,dX=0 .
\]
The moment costs are at most \(5+9+2=16\) and \(4+9+3=16\).
The fixed nine-node quadrature on \(0,1\) and the roots of \(D\)
is exact through degree fifteen with all weights paid nonzero.
The terms at \(0,1\) die by \(X\) and \(Q(1)Z(1)=0\).
The remaining tests isolate each missing internal root, of
which there are at most five for \(v=3\), four for \(v=4\),
and three for \(v=5\). Hence \(Q\) is divisible by
\[
 Q_0(X)=
  \left(\prod_{\gamma:\,D(\gamma)=0,\;\gamma\notin M}(X-\gamma)\right)
  \begin{cases}1,&1\in M,\\ X-1,&1\notin M.\end{cases}           \tag{2}
\]
This works in a splitting extension without a numerical
ordering on its roots.

For \(v=3,4\) the scalar part of the
[width-24 rank-one proof](../erk16-paid-reflected-rank-one-full-band/README.md)
already excludes the **same** \(Q_0\) and physical tests (1).
The scope of that scalar replay is the set \(M\) and the
last clock (for three labels), or the last two chronologically
different clocks (for four). With the extra physical stage
at width 25, a four-label contrast can have a repeated
physical clock. The scalar argument still applies: all
later repeats are killed in (1), and the finite replay
lists every possible pair \(b,a\) of distinct labels for
the same set, permitting any order of the two other labels.
If \(1\in M\), it is the unique first-origin label, so
both \(b,a\) are internal.

## 2. Five labels earn a literal forward stop

We now have five distinct numerical labels on exactly five
physical contrast rows. The count \(m+h+5+1\le25\) forces
\(m=15,\ h=4,\ f_5=5\) and uses all physical rows. Accordingly
\(\mathcal H=F_5\cap\mathcal H\). Write \(q(X)=Q(1-X)\) and
choose \(g\in\mathcal H\) to match the original values of
\(q(c)-w\) on all four blind rows. The actual grade-five
column
\[
                            \theta=q(c)-w-g
\]
is supported on the five physical contrast rows and possibly
the terminal. It vanishes on the seed by the original fit,
and on blind rows by construction. Every contrast has
\(w_i=g_i=0\); the first equality holds by \(d_i=0\) and
\(yb_i\ne0\) in the second fit. Thus \(\theta_i=q(c_i)\ne0\)
on the original contrast.

For any \(\deg R\le1\), the actual \(A(\theta R(y))\)
has scalar model \(J(q(X)R(1-X))\) in the forward clock and a
pure correction in \(F_{6+\deg R}\subseteq F_7\).
At each contrast coordinate the correction is zero by the
paid rank-two pairing from §1. If the origin is not in
contrast, the physical earliest contrast, with reflected
clock \(c_\ast\), has no preceding \(\theta\)-support.
Its two true reads, for \(R=1,Y\), are
\[
           \int_{c_\ast}^1 Q(Y)\,dY=0,\qquad
           \int_{c_\ast}^1 YQ(Y)\,dY=0 .
\]
If the origin is in contrast, the first nonorigin physical
contrast has only the origin as preceding \(\theta\)-support.
The true multiplier \(R(Y)=Y-1\) kills it, giving
\(\int_{c_\ast}^1(Y-1)Q(Y)\,dY=0\) there.
In each case the terminal is later than the read.
The literal polynomial reflection follows by differentiating
the two expressions of degree at most seven and comparing
their anchored constants, using only paid integers.

## 3. Exact five-label arithmetic

In the five-label case (2) has degree three. Write
\(Q=Q_0(u+vX+wX^2)\), with nonzero coefficient vector.
Use the three genuine reverse rows (1), followed by the one
or two genuine forward rows just proved; columns are the
same tests on \(Q_0,XQ_0,X^2Q_0\). All \(3\)-by-\(3\)
minors would vanish on this actual nonzero vector.

The replay reuses the exact finite free degree-48 Jacobi
tower, its signed-permutation orbit enumerator and its norm
operation from the pinned width-24 rank-one arithmetic.
First take the minor of the three reverse rows. Next
take the last two unmasked reverse rows and the first
forward row. If the origin is outside the contrast, also
take that pair of reverse rows with the second forward row.
Each minor that vanishes on the actual geometric labels
has zero norm in the original characteristic; the tower
is finite free over the paid localization, not assumed a
field. All primitive degrees and denominator factors are
within the already paid field.

With the origin in contrast, 840 ordered interior lists
give 25 orbits, and the first two paid-stripped numerator
norms have gcd one on each. With the origin outside,
2520 ordered lists give 60 orbits; 56 use the first two
norms and four require the third. The relevant gcd is one
in every orbit. Thus no positive characteristic greater
than sixteen survives, nor does characteristic zero.
The replay retains individual orbit sizes, exact rational
norm digests and a direct multiplication-matrix check at
one orbit per origin case.

Run with python-flint and the pinned sibling width-24 packet:

    python3 replay.py
