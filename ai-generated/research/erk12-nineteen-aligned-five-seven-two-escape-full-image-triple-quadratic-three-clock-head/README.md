# Three quadratic peers force a three-clock fifth complement in the full-image lower-marker chart

**Theorem.** Retain the full ordinary-image
aligned nineteen-stage real ERK12 core chart
of the
[endpoint-marker uniform exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-uniform-exit/README.md).
Assume its genuine endpoint marker
\(m=D_5(c)+e_1-e_{19}\) lies in the lower
space \(\mathbb Rd+vP_2\), so
\(m=a_0d+vM_2(c)\).
Here \(p,q\) are the two distinct fixed
interior roots of \(M_2\), each with
three nondirty physical peers,
\(P=D_5/M_2\) is the complementary
fixed cubic, and the genuine pure square
is
\[
                         v^2=vR_3(c)+wQ_1(c),\qquad Q_1\ne0 .
\]
Suppose the actual \(d\)-support has
three physical peers, all of clock
\(\theta=c_2\).
Then \(\theta\ne p,q\),
\(Q_1(\theta)=0\), and:

* The eight other original nondirty
  nonendpoint nonhost physical positions
  have eight distinct clocks, all
  with \(D_5(c_i)\ne0\).
  On these positions \(v=P(c_i)\),
  and a single polynomial \(S_2\) of
  degree at most two gives
  \(w_i=v_i S_2(c_i)\).
* In fact the polynomial equality
  \(R_3=P-Q_1S_2\) holds.
  The genuine new grade-five head
  \(u=w-vS_2(c)\) is supported only
  at the three numerical clocks
  \(\theta,p,q\), and has
  \[
                       v^2=vP(c)+uQ_1(c).
  \]
  Moreover
  \[
                       d\odot u=uT_2(c),\qquad
     T_2\ \text{a nonzero scalar multiple of }M_2,\quad
                       T_2(\theta)=d_2 .
  \]

These are exact original-coordinate
necessities on the three-quadratic-peer
subchart. Neither it nor the other
remaining width-nineteen cases are
yet excluded. The unrestricted real
ERK12 interval remains **19--20**.
This is written exact polynomial
and local rank reasoning, not a
native Lean certificate.

## 1. Local rank and the eight other positions

By the
[weighted reflected transpose theorem](../erk-weighted-reflected-transpose-order-criterion/README.md),
all ordinary \(b_i\ne0\), and in this
full-image branch
\[
 \begin{gathered}
 F_5=\mathbb Rd+vP_2+\mathbb Rw,\quad
 F_6=\mathbb Rd+vP_3+wP_1,\quad
 W=(BF_5)^{\mathsf T},\\
 Bd=\lambda h,\quad Bv=\alpha g,\quad
 \lambda\alpha\ne0,\quad
 K=\mathbb Rh,\quad U=\mathbb Rd .
 \end{gathered}
\]
Here \(P_j=\mathbb R[X]_{\le j}\),
\(B=\operatorname{diag}(b)\),
and \(g=hA\).
The quadratic \(d\) has its
nonzero common amplitude
\(d_2\ne0\) on its three peers.
The row \(h\) is supported
precisely there.
Also \(d\odot v=0\).

If their clock \(\theta\)
equalled either of the two
host clocks \(p,q\), there
would be six physical peers
at that clock (three \(d\)-peers
and three nondirty host peers).
Their local \(E_6\)-features are
\(1,d,v,w\), giving rank at
most four, so at least two
independent localized row
annihilators in \(W\).
This contradicts
\(K=\mathbb Rh\).
Thus \(\theta\ne p,q\).

At the three actual \(d\)-peers
\(v=0\), and \(w\) does not
have a single common value:
otherwise all three \(E_6\)
features would agree and
again give two independent
localized annihilators.
Since \(w_2=0\) and
\(d_2\ne0\) is the common
nonzero \(d\)-amplitude,
the true pure square has
\(0=w_i Q_1(\theta)\) at these
peers, with at least one
nonzero \(w_i\).
Hence \(Q_1(\theta)=0\).
The nonzero affine \(Q_1\)
has this sole root.

Let \(\mathcal T\) be the
remaining nondirty physical
positions away from the
two literal endpoints and
the two host groups.
There are exactly
\(19-3-2-6=8\).
At each, \(v_i=P(c_i)\)
by the exact endpoint
marker, even if its value
is zero. The host triples
have full local rank for
their \(1,v,w\)-features:
a localized row supported
on the nondirty triple
could not be a nonzero
multiple of \(h\),
which is supported on
the disjoint \(d\)-peers.
In particular the two
feature columns \(v,w\)
are independent on
each host.

## 2. Exact ordinary row on those eight positions

Any \(W\)-row has
the form
\[
                    (B[a d+vL_2(c)+\gamma w])^{\mathsf T},
\]
where \(L_2\in P_2\).
Suppose it is
supported on \(\mathcal T\).
At host \(p\),
using invertibility
of the individual
\(b_i\) and local
independence of \(v,w\),
its zero read
forces \(L_2(p)=0\)
and \(\gamma=0\).
The other host
then forces
\(L_2(q)=0\).
At the actual
\(d\)-support,
the remaining
\(d\)-coefficient
must be zero.
Consequently the
space of such
supported rows
is exactly the
one-dimensional
line spanned by
the genuine row
\[
                         BvM_2(c).
\]
It is nonzero since
\(B\) is invertible
and the true
\(vP_2\) directions
are independent.
At each \(\mathcal T\)
position it reads
\(b_iD_5(c_i)\) by
\(P M_2=D_5\).

We claim its numerical
pools are nonzero.
At any \(\mathcal T\)-clock
different from \(\theta\),
the actual square with
\(v=P(c)\) gives a unique
\(w\)-value because
\(Q_1\ne0\) there.
Thus two such \(\mathcal T\)
peers would have equal
local \(E_6\) features
\(1,d,v,w\), and their
contrast would be
forbidden because both
are off the \(h\)-support.
If every scalar pool
of \(BvM_2\) vanished,
all individual nonzero
reads would therefore
have to be at its one
possible exceptional
clock \(\theta\).
But a nonzero \(W\)-row
supported on this
single clock is in
\(K=\mathbb Rh\),
whereas \(BvM_2\)
is supported on
\(\mathcal T\), disjoint
from \(h\)'s support.
Impossible.

The true row \(BvM_2\in W\)
has scalar zero moments
through degree six.
Vandermonde now requires
at least eight distinct
nonzero pools, and
there are exactly
eight physical positions
in \(\mathcal T\).
It follows that all
eight clocks are
distinct, and each
\(b_iD_5(c_i)\ne0\).
Thus every \(D_5(c_i)\ne0\),
and consequently \(P(c_i)\ne0\).

The annihilator of the
projection of \(E_6\)
to \(\mathcal T\)
is precisely the
one supported \(W\)-line
proved above.
Hence that projection
has rank \(8-1=7\).
Its scalar polynomial
span \(P_6(c)|_{\mathcal T}\)
already has rank seven
by distinctness.
Thus its \(w\)-projection
must be the evaluation
of a polynomial
\(\widehat S\in P_6\) there.
The true square gives
\[
             Q_1(c_i)\widehat S(c_i)
                     =P(c_i)(P(c_i)-R_3(c_i))
                                     \quad(i\in\mathcal T).
\]
The two sides are
polynomials of degree
at most seven
and agree at eight
distinct labels,
so equality holds
as polynomials,
including the
possibility of
\(Q_1(c_i)=0\)
at a measured
\(\mathcal T\)-clock.
Since \(Q_1\) is
genuinely affine
and the right side
has degree at most
six, \(\widehat S\)
has degree at most
five.
Write \(S_5=\widehat S\).
We have established
\[
                  Q_1 S_5=P(P-R_3),\qquad
                     w_i=S_5(c_i)\ (i\in\mathcal T).          \tag{1}
\]

## 3. One genuine pure product reduces the interpolated head

The original true
\(d\odot w\) is pure
of grade at most
seven.
The exact two-escape
forward spread gives
\[
 F_7=\mathbb Rd+vP_4+wP_2+
                               \mathbb R(JF)(c).
\]
At literal terminal,
the head factors \(d,v,w\)
are all zero, but
\(JF(1)=1/42\ne0\).
Thus the terminal
read kills the last
coefficient in the
expansion of
\(d\odot w\):
\[
                  d\odot w=a d+vL_4(c)+wT_2(c).             \tag{2}
\]
On the eight positions
\(\mathcal T\) we have
\(d=0,v=P(c),w=S_5(c)\).
The right side must
vanish there.
Its corresponding
polynomial has
degree at most
seven:
\(P L_4+S_5T_2\).
By the eight distinct
labels it vanishes
identically.

On both nondirty
host triples the
same genuine
identity (2)
gives zero.
Since the local
\(v,w\)-columns
are independent
at both,
we obtain
\(L_4(p)=T_2(p)=0\)
and \(L_4(q)=T_2(q)=0\).

Finally at the
three \(d\)-peers,
the exact (2)
is
\[
                       d_2 w_i=a d_2+w_i T_2(\theta).
\]
Their different
\(w\)-values force
\(T_2(\theta)=d_2\ne0\)
by subtraction,
and then
\(a=0\).
Thus \(T_2\)
is a nonzero
polynomial of
degree at most
two, vanishing
at the distinct
\(p,q\). It is
a nonzero constant
multiple of \(M_2\).
Its two roots
are disjoint from
the three roots
of \(P=D_5/M_2\),
so \(\gcd(T_2,P)=1\).
The polynomial
identity
\[
                        P L_4+S_5 T_2=0
\]
therefore forces
\(P\mid S_5\),
by elementary
divisibility
in \(\mathbb R[X]\).
Write \(S_5=P S_2\)
with \(\deg S_2\le2\).
Equation (1) becomes
\(Q_1 P S_2=P(P-R_3)\);
cancel the nonzero
polynomial \(P\)
to get
\(R_3=P-Q_1S_2\).

Define the genuine
adjusted head
\(u=w-vS_2(c)\in F_5\).
It is zero on
all eight
\(\mathcal T\)
positions, and
on both literal
endpoints.
Thus its only
possible support
clocks are
\(\theta,p,q\).
Substitution in
the original square
gives
\(v^2=vP+uQ_1\).
From (2),
\(a=0\) and
\(L_4=-S_2T_2\)
by the same
nonzero \(P\)
cancellation,
and since
\(d\odot v=0\),
we obtain
\[
                         d\odot u=uT_2(c).
\]
All asserted
support and
coefficient
reductions follow.
No stage-bound
change beyond this
subchart is claimed.
