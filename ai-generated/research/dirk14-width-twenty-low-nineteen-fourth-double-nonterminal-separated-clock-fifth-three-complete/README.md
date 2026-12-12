# Complete the separated nonterminal local-third case at fifth pure rank three

**Scoped theorem.** No original real ordinary lower
triangular twenty-stage Runge–Kutta tableau of order
fourteen has genuine ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,18,19,20),
\]
\(f_5=3,\ c_s\ne1\), three-dimensional invariant
adjoint core \(U\subset M_4\), and \(K=M_3\)
supported on a single clock with \(U/K\) at a
**different** clock. Grade is rooted size minus
one, \(M_j=\operatorname{Ann}E_{13-j}\).
No square-vanishing premise on the grade-six
trace is used. This is not a nonlocal \(K\)
or an unrestricted stage-bound result.

The original last weight is nonzero
(otherwise directly trim), and full
\(E_{12}\) gives \(D_1=0\).
Thus the true \(q=D_2\) has nonzero
terminal component and spans \(M_2\).
The single \(K\)-clock must be
\(a_*=c_s\), with reflected value
\(\alpha=1-a_*\ne0\).
Write \(\sigma\ne\alpha\) for the
extra reflected clock of \(U/K\).
It is proper (\(\sigma\ne0\))
by the exact buried-weight cut
used below. Write \(s_*=1-\sigma\).
Thus the whole \(U\) is on exactly the
two forward clocks \(a_*,s_*\).

## 1. A genuine weighted reflected zero in both first-defect branches

Work first in original reflected
chronology, \(Y=1-C\), \(N\) the
reversed transpose and \(v\) the
raw weights. Let \(a,b\) be the
first two distinct proper scalar-live
witnesses of the full causal \(U\)
quotient. By the
[buried-weight proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md),
both head entries there are nonzero;
\(\sigma\notin\{0,a,b\}\).
The intermediate \(K\) quotient has a
single extra \(U/K\) pivot at a
physical row \(j\) of clock \(\sigma\)
strictly before \(b\).
Its intermediate weight is nonzero
and in this case is the **original
raw** weight as well, since \(K\)
lives only at \(\alpha\).
The full early head and scalar
silent-row conclusions are on
retained physical rows; we will
not apply them to raw deleted
weights.

Set \(r=Nq-\alpha q\in K\), \(\lambda=2/\alpha^2\),
\(\widehat v=v-\lambda q\).
Its scalar moments are unchanged
because \(q\) is localized and kills
the unit. In particular \(\widehat
v_s=0\). The true shifted defects
in the original matrix are
\[
           \widehat D_1=-\lambda r,\qquad
           \widehat D_2=-\lambda\alpha r .
\tag{1}
\]
The first actual proper shifted
weight must have a **strictly earlier
weighted zero**. Otherwise preceding
shifted weighted inputs are zero.
For that first row with proper clock
\(p=\alpha\), the actual difference
\(\widehat D_2-\alpha\widehat D_1\)
would be \(p^2\widehat v_i/2\ne0\),
independently of its diagonal,
contrary to (1). For \(p\ne\alpha\)
both right-hand defects in (1)
vanish since \(r\) is localized.
The same diagonal would then equal
both \(p\) and \(p/2\), impossible.
This covers both \(r=0\) and \(r\ne0\).

The first actual proper shifted
weight occurs **before** \(a\).
If \(j<a\), the raw nonzero weight
at \(j\) survives the shift
(\(\sigma\ne\alpha\)), so this is
immediate. The case \(j=a\) is not
possible because their clocks differ.
If \(j>a\), no strictly earlier
proper weights remain in the
intermediate \(K\) quotient before
its \(a\)-row: its sole extra
line starts at \(j\).
Were \(NK\subset U\), its
degree-one and degree-two
primitive discrepancies would
both be supported on the only
remaining extra clock \(\sigma\).
The original errors are killed
by the \(K\)-quotient and its
omitted advance would lie in
the projected \(U/K\).
Hence at \(a\ne\sigma\) the
two exact primitive reads
would require both diagonals
\(a/2\) and \(a/3\). Thus
\(NK\not\subset U\) in this
placement. Since \(Nq\in K\),
the projected \(N\) of any
complementary vector of \(K\)
is a nonzero **constant**
head. Such a vector begins
strictly before \(a\): its
first nonzero physical row
is a \(K\) pivot and cannot
coincide with the retained
\(a\)-row, and causality rules
out a later start.

If \(r\ne0\), it is such
a complementary vector since
\(r_s=0,\ q_s\ne0\). At
its first actual nonzero
row \(t<a\), (1) gives
\(\widehat D_2(t)\ne0\).
There must therefore be some
proper shifted weight
through \(t\), else all
of \(Y\widehat v\) and its
target are zero there.
If \(r=0\), the true first
two shifted defects vanish.
The true third is
\[
 d_*=\widehat D_3=D_3-\tfrac23\lambda\alpha^3 q\in K .
\]
It is terminal-zero and
starts exactly at the
first actual proper shifted
weight (its value there
is \(p^3\widehat v_t/6\)
by the paid \(p/2\) diagonal).
Thus \(d_*\) is a complementary
vector of \(K\) and that first
weight is before \(a\).
This finishes both actual
placements and both defect
cases without assuming a
grade-six square vanishes.

Take the first weighted zero \(o\)
now proved before \(a\).
It is an actual raw,
retained, ordinary-weighted
and head-dead row:
the shift and both deleted
clocks are proper, and the
affine-root cap from the
buried result applies.
Consequently \(e_o\in E_7\),
and the true pairing with
\(b_o\ne0\) forces \(F_6\)
and \(F_7=F_6+CF_6\)
to vanish there.
Also \(e_o\notin E_6\)
by the direct scalar seventh
split, as in the
[single-clock proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-nonterminal-same-clock-fifth-three-complete/README.md).
Its scalar profile is the
fixed \(G=xL_7'/56\) of
the true marked axis,
by the same endpoint
\(x(1-x)\) Gram argument
as in the
[fifth-four sink proof, §1](../dirk14-width-twenty-low-nineteen-fourth-double-nonterminal-local-third-fifth-four-complete/README.md).

## 2. Two-clock raw support pays the actual degree-six pure sink

Before \(o<a\) every raw
head entry outside the two
core clocks \(\alpha,\sigma\)
is zero: all retained head
entries before \(a\) are
zero, and projection modifies
only the two clock fibres.
For any integer \(i\ge0\)
and \(u\in U\),
\(C^i u\in U\) and its
advance lies in \(M_5\),
which kills \(e_o\).
For \(\xi R(Y)\in M_6\),
\(\deg R\le2\), the
raw input \(C^i\xi R(Y)\)
on the whole prefix
through \(o\) is exactly
\(\xi\ell(Y)\) for the
affine interpolant \(\ell\)
on \(\alpha,\sigma\).
This equality uses two
distinct actual clocks,
and includes rows of
zero head. Causality
gives
\((N C^i \xi R(Y))_o =
(N\xi\ell(Y))_o=0\)
because the latter input
is in \(M_5\).
Hence \((NC^i M_6)_o=0\)
for every \(i\). In
forward indexing this is
\(z^{\mathsf T}C^i A e_o
  =(A^{\mathsf T}C^i z)_o=0\)
for every \(z\in M_6\),
i.e. \(C^i A e_o\in E_7\).
In particular the degree-seven
adjoint band cut at \(o\)
is the true rank-seven
\(U+\xi\mathcal P_3\)
since \(e_o\notin E_6\).

For the original weighted
tap sums \(S_\alpha,S_\sigma\)
from the two proper clock
fibres through \(o\)'s
strict reverse prefix,
\(D_2(o)=D_3(o)=0\)
gives
\[
        \alpha S_\alpha+\sigma S_\sigma=0,\qquad
        \alpha^2 S_\alpha+\sigma^2 S_\sigma=0 .
\]
All other strict weighted
inputs are zero, since
\(o\) is the first
weighted zero and before
\(a\). The determinant
\(\alpha\sigma(\sigma-\alpha)\)
is nonzero. These two
actual sums vanish.
Then \(D_1(o)=0\) and
\(v_o\ne0\) force the
literal \(A_{oo}=0\).
It follows that
\((N(vY^m))_o=0\) for
every \(m\ge0\): proper
sums vanish and the
diagonal is zero.
Equivalently \(A e_o\)
has zero ordinary
clock moments of all
degrees. The already
proved \(C^i A e_o\in E_7\)
have anchored scalar
profiles whose degree-six
moments vanish.
Their profiles are zero,
by testing \(xQ\) against
\(Q\). Thus the whole
clock span of \(A e_o\)
is invariant inside
\(F_7\), hence in \(F_6\)
by the true forward unit
clock exit. In particular
\(w_o=Ae_o\in F_6\),
supported strictly after
\(o\) in forward order.

Every later forward raw
off \(a_*,s_*\) is
ordinary-unweighted and
head-dead by the same
reflected prefix.
Its coordinate axis is
therefore in \(E_7\), and
its anchored degree-six
moment test likewise
gives \(F_7\). Each such
local axis is invariant,
so belongs to \(F_6\).
No fifth pure axis
membership is assumed.

## 3. A nonzero fixed integral and the actual grade-five sensor

We use the following scalar
identity, not a restriction on
the tableau's ordinary
quadrature:
\[
       \int_0^1\frac{G(x)}{x-u}\,dx\ne0
       \quad\text{at every root }u\text{ of }G.
\tag{2}
\]
For \(u=0\) the integral is
\((L_7(1)-L_7(0))/56=1/28\).
For an interior derivative
root put \(L=L_7\) and
\(V=x(1-x)L'\).
The exact Legendre identities
are \(V'=-56L\) and
\(\int L^2=1/15\), with
\(L\) orthogonal to degrees
at most six on \([0,1]\).
The six interior derivative
roots interlace the seven
simple interior roots of
\(L\). Each of the eight
roots \(r\) of \(V\) is
simple and satisfies
\(L(r)\ne0\) (at an
interior multiple zero
of \(L,L'\), uniqueness
for its differential
equation would give
\(L=0\)). The scalar
degree-seven interpolation
weights at these eight
nodes are
\(\int\ell_r\), where
\(\ell_r=V/[(x-r)V'(r)]\).
To compute them explicitly,
compare leading terms:
\[
 \int L\ell_r=\frac{1}{8L(r)}\int L^2,\qquad
 \int (L-L(r))\ell_r=-\frac{1}{7L(r)}\int L^2 .
\]
The first follows since
the leading coefficient
of \(\ell_r\) is that
of \(L/(8L(r))\).
For the second use
\(P=(L-L(r))/(x-r)\)
of degree six and
\(\int V P =-\int L
[(x(1-x)P)']=8\int L^2\),
again by leading terms
and orthogonality.
Subtracting pays
\(\int\ell_r=1/[56L(r)^2]\).

The polynomial \(G/(x-u)\)
at interior \(u\) has
nonzero interpolation
values only at \(u,1\).
They are \(-L(u)/(1-u)\)
by the differential
equation and \(1/(1-u)\),
respectively. Thus its
degree-six integral is
\((1-1/L(u))/(56(1-u))\).
For completeness
\[
 \left(L^2+\frac{x(1-x)}{56}(L')^2\right)'
                       =\frac{2x-1}{56}(L')^2
\]
shows \(|L(u)|<1\)
at every interior point:
the energy is one at
both endpoints, decreases
strictly to the midpoint
and increases strictly
thereafter (a nonzero
polynomial derivative
has only isolated
zeros). This proves (2)
with no sampling or
numerical weight sign
hypothesis.

Take \(f\in E_5\) that
vanishes on all original
forward rows before \(o\),
with scalar profile \(P\).
Let \(\Omega=(x-a_*)(x-s_*)\).
Apply \(\Omega(C)\) to
this original \(f\) in
grade seven and subtract
its later off-fibre entries
using the pure singleton
axes from §2. The result
is \(\Omega(1) f_o e_o\).
In the actual direct
scalar seventh split,
\[
                 \Omega(x)P(x)=\Omega(1) f_o G(x).
\]
In fact \(\Omega(1)=
(1-a_*)(1-s_*)=\alpha\sigma\ne0\).
If \(f_o\ne0\), both
\(a_*,s_*\) are therefore
roots of \(G\).
The actual \(Af,ACf\)
vanish at \(o\), because
their inputs vanish
strictly earlier and
\(A_{oo}=0\). Their
scalar profiles \(JP\),
\(J(xP)\) are read there
exactly: their grades
are six, seven and
\(F_6,F_7\) vanish
at \(o\).
Thus \(\int P=\int xP=0\).
But then
\[
     0=\int_0^1(x-a_*)P(x)\,dx
       =\Omega(1) f_o\int_0^1 \frac{G(x)}{x-s_*}\,dx
\]
contradicts (2).
So every such \(f\)
has \(f_o=0\), which
pays the actual row
relation \(z_o=1\),
\(z^{\mathsf T}E_5=0\),
ending at \(o\).

## 4. Actual order-preserving conclusion

Now the complete actual
\(F_{j-1}\) covariance
is exactly the
[single-clock proof, §3](../dirk14-width-twenty-low-nineteen-fourth-double-nonterminal-same-clock-fifth-three-complete/README.md#3-a-grade-five-row-relation-and-a-grade-six-pure-perturbation):
the update \(A-w_o z^{\mathsf T}\)
is causal, changes only
rows strictly after \(o\)
with a nonzero original
column-\(o\) tap, preserves
clocks, and zeroes
the entire column.
This removes taps
**out of** the stage;
its own incoming row
and its earlier taps
are unchanged.
Its first changed rooted
stage grade is at least
seven, along \(F_6\).
Unary advance and a single
changed factor per
nonunary product through
grade thirteen keep all
errors in the earlier
pure \(F_{j-1}\).
Thus full rooted order
fourteen, all ordinary
and pure rank spans
there, and the actual
mark persist.
Move the actual sink
\(o\) to literal last,
keeping the other order.
Since no other row uses
it and its true inputs
remain earlier, this
is again lower triangular.
It gives the genuine
terminal-one weighted
mark at the same ranks
and \(f_5=3,\ \dim U=3\).
The
[actual marked fifth-three exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-terminal-one-marked-fifth-three-complete/README.md)
now applies, contradiction.

The proof adds no numerical
or Lean execution. It
settles the separated
terminal-local \(K\) case
at the stated exact tuple,
not a nonlocal \(K\) or
unmarked terminal-one
case.
