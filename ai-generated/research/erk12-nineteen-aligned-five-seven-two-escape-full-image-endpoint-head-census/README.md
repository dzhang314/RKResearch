# Exact pool censuses when the endpoint contrast is the fifth head

**Theorem.** In the real full ordinary-image
single-clock core chart of aligned
nineteen-stage ERK12 with
\((f_5,f_6)=(5,7)\), full spread
and two-escape flag, suppose the
genuine endpoint contrast
\[
                        m=D_5(c)+e_1-e_{19}
\]
is independent of \(\mathbb Rd+vP_2\),
where \(d=Ac-c^{\odot2}/2,\ v=Ad\).
Use \(m\) as its genuine fifth
pure head. All \(b_i\ne0\), and
the quadratic support is exactly
physical 2 and 18 by the
[full-image endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-uniform-exit/README.md).
Write the true square as
\[
                        v^2=vR_3(c)+mQ_1(c).
\]
Then:

* If \(Q_1=0\), there are exactly
  ten individual nonzero \(v\)-entries,
  at ten distinct numerical clocks.
  The other five original nondirty,
  nonendpoint physical positions
  (with \(v=0\)) have distinct
  clocks and all satisfy
  \(R_3(c_i)D_5(c_i)\ne0\).
  In particular they are not
  roots of the fixed \(D_5\).
* If \(Q_1\ne0\) and all numerical
  \(g\)-pools vanish, there are exactly
  seven active \(v\)-labels, each with
  two different nonzero \(v\)-values,
  consuming fourteen physical positions.
  Besides the literal endpoints and
  the two \(d\)-peers there is exactly
  one further physical position \(k\),
  with \(v_k=d_k=0\),
  \(Q_1(c_k)=0\), \(D_5(c_k)\ne0\).
  The seven active labels also
  have \(D_5(c_i)Q_1(c_i)\ne0\).

  With \(H_8\) the monic hull of
  those seven labels and \(c_k\),
  the exact scalar ordinary Cauchy
  difference from the fixed
  seven-node Lobatto rule is
  \[
             \mathcal B(X)=\frac{\nu}{D_5(X)H_8(X)},
                          \quad \nu\ne0 .
  \]
  Consequently at every fixed
  interior node \(\eta\),
  \[
                  \omega_\eta D_5'(\eta)H_8(\eta)=-\nu .
  \]
  In particular \(H_8\) has a
  real root in each of the four
  open intervals between adjacent
  fixed interior roots.

These are necessary conditions for
the two stated subcharts. No full
width-nineteen exclusion is claimed,
and the unrestricted real ERK12
bound remains **19--20**.
Written exact rank and moment proof,
not a new native Lean certificate.

## 1. Common setup and localized features

Use the
[weighted reflected transpose theorem](../erk-weighted-reflected-transpose-order-criterion/README.md)
and the
[full-image endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-uniform-exit/README.md).
The actual \(d\)-line is supported
on 2 and 18 at one clock
\(\theta\ne0,1\).
The actual backward \(h\)-row
is supported on the same pair,
has opposite nonzero reads, and
\(Bd=\lambda h\) with \(\lambda\ne0\).
Thus the corresponding two
ordinary weights are opposite.
Moreover \(Bv=\alpha g\) with
\(\alpha\ne0,\ g=hA\).
The \(d\)- and \(v\)-supports
are disjoint, and \(v\) vanishes
at literal endpoints.
The actual flag, after choosing
\(m\) as the independent head, is
\[
 \begin{gathered}
 F_5=\mathbb Rd+vP_2+\mathbb Rm,\quad
 F_6=\mathbb Rd+vP_3+mP_1,\\
 E_6=P_6(c)+F_6,\quad
 W=\mathbb Rh+gP_2+\mathbb R Bm,\quad
 K=\mathbb Rh .
 \end{gathered}
\]
Here \(P_j\) denotes the scalar
polynomials of degree at most \(j\),
and the rows \(Bv,Bm\) are
transposed when used as row
functionals.
On every original physical
nonendpoint \(m_i=D_5(c_i)\),
whereas \(m_1=m_{19}=0\).

On the nondirty, nonendpoint
peers of any one clock the full
\(E_6\)-feature space is only
\(1,v\), since \(d=0\)
and \(m=D_5(c)\) is fixed.
Any localized annihilator
supported on this subset must
be zero because \(K=\mathbb Rh\)
is supported on \(d\).
Thus each such subset has at
most two physical peers, and
two must have different
\(v\)-values.
This holds even if the
clock is also the \(h\)-clock.

The original genuine forward
first-five head
\(w_f=A((C-tI)v)\)
from the
[core cubic theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-cubic/README.md)
has nonzero \(m\)-coefficient
when expanded in \(F_5\),
since it is independent
of \(\mathbb Rd+vP_2\).
The analogous genuine
reflected head \(w_b\)
has the same property
by the reflected transpose
theorem and its true
opposite-end core reserve.
Their actual coefficients
of \(m\) need not agree.
Their first-five reads
at original physical5
and opposite physical15,
respectively, are nonzero.

## 2. Uniform cubic square: ten original active labels

Suppose \(Q_1=0\).
Then at every active
\(v\)-coordinate,
\(v_i=R_3(c_i)\ne0\).
Two such peers at the
same clock would have
the same \(v\)-read, contrary
to §1, so every active
label is singleton.
All their \(g\)-reads
are nonzero because
\(Bv=\alpha g\) and
all \(b_i\ne0\).
Thus their scalar
\(g\)-pools are nonzero,
and the exact zero
moments of \(g\)
through degree eight
require at least ten
distinct active labels.

The first actual equal-clock
pair 4,5 has unequal
\(v\)-reads and \(v_4\ne0\).
Uniformity forces \(v_5=0\).
Its genuine forward
head \(w_{f,5}\ne0\)
then comes entirely
from the nonzero
\(m\)-coefficient,
because \(d_5=v_5=0\).
Thus \(m_5=D_5(c_5)\ne0\).
Likewise at the opposite
pair 15,16, \(v_{15}=0\),
\(v_{16}\ne0\) and
\(m_{15}=D_5(c_{15})\ne0\)
by the true reflected head.
The paired clocks
\(p=c_4=c_5\) and
\(q=c_{15}=c_{16}\)
are distinct because
their active members
would otherwise violate
singleton active labels.

Let \(H\) be the actual
physical active set.
The restriction of \(E_6\)
to \(H\) is precisely
the polynomial span
\(P_6(c)|_H\), since
on \(H\) the three
other pure parts
are \(d=0\),
\(v=R_3(c)\) and
\(m=D_5(c)\),
of their indicated
polynomial degrees.
There are at least
ten distinct labels,
so this projection
has rank seven.
A \(W\)-row supported
only on \(H\) must
have zero coefficient
of \(Bm\): on physical5
we have \(h=g=0\),
\(Bm_5\ne0\).
Then it also has zero
\(h\)-coefficient since
\(h\) is supported
outside \(H\).
Thus the actual
supported annihilator
is \(gP_2\), of rank
three. It follows that
the number of physical
positions in \(H\) is
\(7+3=10\) exactly.

The remaining nine
positions consist of
two \(d\)-peers,
two literal endpoints,
and five nondirty
nonendpoint sites
\(S\), all with \(v=0\).
Denote the whole
inactive coordinate
plane by \(Z\).

On \(Z\), the
\(W\)-constraints are
\(h\) on the \(d\)-pair
and \(Bm\) on that
pair and \(S\).
The \(Bm\)-restriction
to the \(d\)-pair
is proportional to
\(h\), by the common
\(m=D_5(\theta)\)
and \(Bd=\lambda h\).
Its endpoint reads
are zero.
The constraint on
\(S\) itself is
the nonzero row
\((b_i D_5(c_i))_{i\in S}\),
with nonzero entries
at both physical5
and 15.
Consequently the
projection of
\(E_6\cap Z\)
to these five
coordinates is exactly
the hyperplane
\[
               \sum_{i\in S} b_i D_5(c_i)u_i=0.              \tag{1}
\]

On the other hand
write an actual
\(E_6\)-vector
supported on \(Z\)
as
\(P_6(c)+a_0d+vL_3(c)+mJ_1(c)\).
Its zero reads
on the ten active
distinct labels
give the polynomial
identity
\[
                    P_6+R_3 L_3+D_5 J_1=0
\]
because its degree
is at most six.
At the five
nondirty nonendpoint
inactive sites
this leaves the
values \(-R_3(c)L_3(c)\).
Conversely every
such polynomial
\(L_3\in P_3\)
gives an actual
\(E_6\)-vector
\(vL_3(c)-R_3(c)L_3(c)\)
zero on \(H\).
Therefore (1)
is exactly the
space
\[
                         R_3(c)P_3(c)|_S .                 \tag{2}
\]

If \(R_3(c_i)=0\)
for any \(i\in S\),
the hyperplane
(2) would have a
zero \(i\)-coordinate.
Its one-dimensional
annihilator
would contain
that axis row
and be precisely
its span.
But the actual
annihilator from
(1) has nonzero
reads at both
physical5 and 15,
contradiction.
If any two physical
sites of \(S\) shared
one clock, the same
hyperplane (2)
would have equal
reads on them.
Its one-dimensional
actual annihilator
would be proportional
to their axis
contrast.
Again it has
nonzero reads at
both physical5
and 15, so those
two would have
to be exactly
this same-clock
pair, impossible
because \(p\ne q\).
Thus all five
\(S\)-clocks are
distinct and
\(R_3(c_i)\ne0\)
there.

Equations (1),(2)
give the four
zero scalar
moments of
\[
                         b_iD_5(c_i)R_3(c_i),
                         \qquad i\in S .
\]
These numerical pools
are nonzero as a
family because the
physical5 and 15
entries are nonzero.
At five distinct
labels, four vanishing
moments require every
one of the five pools
nonzero by Vandermonde.
Since the \(b_i\)
and \(R_3\)-reads
are nonzero, all
\(D_5(c_i)\ne0\).
This proves the
first census.

## 3. Nonuniform square with every third-adjoint pool zero

Now suppose \(Q_1\ne0\)
and every numerical
\(g\)-pool is zero.
At an actual
active \(v\)-label
there must be at
least two nonzero
\(g\)-peers, because
each active individual
is nonzero by
\(Bv=\alpha g\)
and all \(b_i\ne0\).
By §1 there are
exactly two such
peers and their
\(v\)-values differ.
Their \(g\)-reads
are opposite,
so the scalar
pool of \(g\odot v\)
there is nonzero:
it is
\(g_i(v_i-v_j)\).
This actual
grade-six row
annihilates scalar
monomials through
degree five.
Thus at least seven
distinct such pools
are needed by
Vandermonde.
They consume at
least fourteen
physical positions.

There are also
the two \(d\)-peers
and the two literal
endpoints, all
\(v\)-silent.
Since the tableau
has nineteen stages,
there are exactly
seven active labels
with two peers each,
and just one other
nondirty nonendpoint
position \(k\) with
\(v_k=0\).
All active peers at
a clock \(x\)
satisfy the genuine
quadratic
\[
                   v_i^2-R_3(x)v_i=D_5(x)Q_1(x).
\]
Its two distinct
roots are the two
actual nonzero
amplitudes there.
Their product is
\(-D_5(x)Q_1(x)\ne0\).
Hence both
\(D_5(x)\) and
\(Q_1(x)\)
are nonzero on
every active label.

Moreover the pooled
ordinary \(b\)-weight
at any active
double label is
nonzero: if
\(b_i+b_j=0\),
then \(b_i v_i+b_j v_j=0\)
from its zero \(g\)-pool
would imply
\(v_i=v_j\),
contradiction.
Consequently the
pooled \(Bm\)-read
there is nonzero
since \(m=D_5(x)\ne0\).
The \(d\)-pair has
zero such pool
from its opposite
ordinary weights
and common \(m\).
Literal endpoints
have \(m=0\).
Thus \(Bm\) has
seven nonzero
pools already,
and its exact
moments through
degree six require
at least eight.
The one remaining
position \(k\)
must have
\(m_k=D_5(c_k)\ne0\).
The genuine
square at \(k\),
where \(v_k=0\),
forces \(Q_1(c_k)=0\).
Its clock is
distinct from
the seven active
ones, all of
which have
nonzero \(Q_1\).
This is the
exact eight-label
support of
the nonzero
ordinary head
pools.

If \(H_8\) is
their monic hull,
the scalar Cauchy
row of \(Bm\)
has exactly these
eight simple poles
with nonzero
residues.
Its seven zero
moments (through
degree six)
force its numerator
over \(H_8\)
to be the nonzero
constant \(\nu\).
Thus it equals
\(\nu/H_8\).

Let \(\mathcal B\)
be the exact Cauchy
difference between
the actual scalar
ordinary measure
and the fixed
seven-node Lobatto
measure.
Matching residues
gives
\[
                    D_5(X)\mathcal B(X)
                             =\mathcal C_{Bm}(X).
\]
Indeed at every
nonendpoint the
marker has \(m=D_5(c)\);
the \(d\)-pool is
zero.
At the fixed interior
nodes \(D_5=0\);
at literal endpoints
their actual weights
\(b_1=b_{19}=1/42\)
cancel the fixed
weights, while
\(m=0\) there.
Any nonliteral
numerical endpoint
copy is counted
through its own
\(D_5(c)\) read.
There is no additional
polynomial part,
by the actual
ordinary moment
agreement through
degree eleven and
the degree-five
multiplier.
This proves the
claimed rational
identity.

At each fixed
interior node
\(\eta\in Z(D_5)\)
all eight active
or sole quiet
nonendpoint labels
are disjoint from
\(\eta\) by their
nonzero \(D_5\).
The possible
\(d\)-pool there
is zero.
The actual
ordinary measure
therefore has
zero net weight
at \(\eta\),
whereas its
fixed weight
\(\omega_\eta>0\).
The residue of
\(\mathcal B\)
at this root is
\(-\omega_\eta\).
The rational
formula then
gives
\[
                       \omega_\eta D_5'(\eta)H_8(\eta)=-\nu .
\]
At successive
simple real roots
of \(D_5\)
its derivative
has alternating
signs, and all
\(\omega_\eta\)
are positive.
Hence the
five displayed
nonzero values
of \(H_8\)
alternate in
sign.
By continuity
a root of
\(H_8\) occurs in
each adjacent
open interval.
No ordering
of physical
chronological
stages has been
asserted.
