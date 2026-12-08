# Exact physical-hull Cauchy identities in the remaining two-quadratic-peer lower-marker chart

**Theorem.** Retain the full-image
lower-endpoint-marker real nineteen-stage ordinary
ERK12 chart of the
[endpoint-marker uniform exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-endpoint-uniform-exit/README.md),
now with exactly two physical \(d\)-peers.
By the genuine reflected transpose these
are literal physical2 and 18.
The triple-quadratic alternative was
excluded in the
[complete triple exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-triple-quadratic-complete/README.md).
As before
\[
  m=D_5(c)+e_1-e_{19}=a_0d+vM_2(c),\qquad
  v^2=vR_3(c)+wQ(c),
\]
where \(M_2\) has the two distinct fixed
interior host roots \(p=c_4=c_5\) and
\(q=c_{15}=c_{16}\), \(P=D_5/M_2\)
is cubic, and \(Q\ne0\) has degree
at most one.

Let \(\mathcal T\) be the nine
nondirty physical sites other than
the literal endpoints and the six
host peers, and let
\[
                       H_9(X)=\prod_{i\in\mathcal T}(X-c_i).
\]
This is the **physical** monic hull:
repeated numerical clocks are included
with their multiplicities.
At every such site \(v_i=P(c_i)\),
and for some nonzero real constant
\(\nu\) there is the exact rational
function identity
\[
 \sum_{i\in\mathcal T}
       \frac{b_iD_5(c_i)}{X-c_i}
                         =\frac{\nu Q(X)}{H_9(X)}.           \tag{1}
\]
In particular, if \(\omega(\xi)\)
denotes the fixed seven-node Lobatto
weights, then
\[
 \begin{aligned}
 \sum_{i=1}^{19}\frac{b_i}{X-c_i}
        -\sum_{\xi\ {\rm fixed}}\frac{\omega(\xi)}{X-\xi}
                    &=\frac{\nu Q(X)}{D_5(X)H_9(X)},\\
 \sum_{i=1}^{19}\frac{b_i v_i}{X-c_i}
                    &=\frac{\nu Q(X)}{M_2(X)H_9(X)} .
 \end{aligned}                                               \tag{2}
\]
These identities include possible
coincidence of exterior clocks with
fixed roots and repeated exterior
clocks, not just the distinct-pole
case.

More precisely:
* If \(Q\) is constant, all nine
  \(\mathcal T\)-clocks are distinct,
  avoid the roots of \(D_5\), and
  \(w\) on them is a polynomial of
  degree exactly six.
* If \(Q\) is affine with sole root
  \(\eta\) not occupied in \(\mathcal T\),
  all nine \(\mathcal T\)-clocks are
  distinct and avoid \(D_5=0\).
  The rational exterior \(w\)-profile
  has a genuine nonzero simple-pole
  remainder at \(\eta\).
* If \(\eta\) has exactly one
  exterior physical peer, then
  \(\eta\) is one of the three
  complementary fixed roots of \(P\),
  and each of the eight other exterior
  clocks is distinct, outside \(D_5=0\).
  The exceptional \(w\)-read differs
  from the degree-at-most-five
  polynomial profile.
* If \(\eta\) has two exterior
  physical peers, the eight distinct
  exterior labels all avoid \(D_5=0\),
  and their nonzero pooled
  \(bD_5\)-reads make (1) a
  canceled single-pole expression.
  No third exterior peer at this
  clock is possible.

These are structural necessities,
not a complete two-quadratic-peer
exit. The unrestricted real ERK12
interval remains **19--20**.
Written exact rank and rational
function proof, not a native Lean
certificate.

## 1. One supported row detects the exact exterior projection rank

In the full-image chart every
ordinary \(b_i\ne0\), and
\[
 F_5=\mathbb Rd+vP_2+\mathbb Rw,\qquad
 F_6=\mathbb Rd+vP_3+wP_1,\qquad
 W=(BF_5)^{\mathsf T},\quad K=\mathbb Rh.
\]
Here \(P_j\) denotes polynomials
of degree at most \(j\), and
\(h\) is supported precisely on
the two \(d\)-peers since \(Bd=\lambda h\),
\(\lambda\ne0\).
Their \(d\)-amplitudes and clocks are
equal; the invariant local row
line \(K\) on that subset annihilates
the constant feature and the \(w\)-feature.
Since it is a nonzero two-peer contrast
and \(w_2=0\), it forces \(w_{18}=0\)
as well. In particular the
two physical \(d\)-peers have
zero pooled ordinary weight by
\(b^{\mathsf T}d=0\).

The true grade-five row
\[
                            \ell=(BvM_2(c))^{\mathsf T}
\]
is nonzero by the independent
pure \(vP_2\) flags and
invertibility of \(B\).
It is supported on \(\mathcal T\):
\(v\) is zero at the quadratic
and literal endpoint peers,
and \(M_2\) vanishes at both
hosts. At every exterior site
it has read \(b_iP(c_i)M_2(c_i)
=b_iD_5(c_i)\).

In fact \(\ell\) spans all
\(W\)-rows supported on \(\mathcal T\).
Such a row has form
\(B(a d+vL_2(c)+\gamma w)\)
up to transposition.
The local \(1,v,w\)-features
have full rank three at each
nondirty host triple; otherwise
a nonzero localized row in \(W\)
supported on that triple would
contradict \(K=\mathbb Rh\),
whose support is disjoint.
In particular \(v,w\) are
independent on each host.
Vanishing there forces
\(\gamma=0,L_2(p)=L_2(q)=0\).
Vanishing on the quadratic
peers then forces \(a=0\).
Thus the row is a multiple
of \(\ell\).
The local annihilator of the
projection of \(E_6\) onto all
nine exterior coordinates
is precisely this
one-dimensional line.
Consequently that actual
projection has rank eight.

At every exterior site,
the actual square gives
\[
                   Q(c_i)w_i=P(c_i)(P(c_i)-R_3(c_i)).
                                                               \tag{3}
\]
At a clock where \(Q\ne0\)
the exterior \(v,w\)-reads
are therefore fixed by the
clock. Two such same-clock
exterior peers would have
identical actual \(E_6\)-features
\(1,d,v,w\), so their nonzero
localized contrast in \(W\)
would be supported disjointly
from \(h\), impossible.
If \(Q\) is affine, only its
sole root \(\eta\) can permit
an exterior repeat. That
fibre has at most two such
physical peers, since their
local feature rank is at most
two (\(v=P(\eta)\) is constant,
\(d=0\), leaving only \(1,w\)).
Three would again give a
localized contrast disjoint
from \(h\).
Thus there are always at least
eight distinct exterior labels.

The nonzero row \(\ell\)
has scalar zero moments through
degree six. Its pooled measure
cannot vanish entirely: all
individual nonzero reads could
then occur only at the sole
possible repeated label
\(\eta\), making \(\ell\) a
nonzero clock-localized member
of \(K\) supported disjointly
from \(h\). Hence the
nonzero pooled measures
have at least eight labels
by the Vandermonde matrix of
moments \(0,\ldots,6\).

## 2. A nonzero affine square coefficient is the exact Cauchy numerator

First take \(Q\) constant.
The exterior clocks are all
distinct by section 1.
Equation (3) gives a polynomial
profile \(S_6=P(P-R_3)/Q\) of
degree at most six.
If its degree were at most five,
both \(w\) and \(cw\) on the
exterior sites would belong to
the scalar evaluation space
\(P_6(c)\). The \(vP_3\) part
also does, since \(v=P(c)\).
Thus \(E_6\)'s exterior
projection would have rank
at most seven, contrary to
the exact rank eight.
Therefore \(S_6\) has degree
six. The actual row \(\ell\)
annihilates \(cw\), and its
first seven scalar moments
vanish; the nonzero leading
coefficient of \(cS_6(c)\)
now forces its degree-seven
moment to vanish too.
All nine distinct scalar
pools are nonzero by
Vandermonde. In particular
their individual \(D_5(c_i)\ne0\).
Their rational Cauchy sum
has constant nonzero numerator
over the monic nine-label
hull, by the exact vanishing
moments through degree seven.
This is (1) after absorbing
the nonzero constant \(Q\).

Now let \(Q\) have sole root
\(\eta\) and nonzero slope.
Divide the polynomial on the
right of (3) by \(Q\), writing
\[
                     P(P-R_3)=Q S_5+\rho,\qquad
                \deg S_5\le5,\quad \rho\text{ constant}.
\]
If \(\eta\) is unoccupied
among exterior positions,
all nine exterior labels
are distinct and
\(w=S_5(c)+\rho/Q(c)\)
there.
The remainder \(\rho\ne0\),
for otherwise the exterior
rank would again be at most
seven. Since \(\ell w=0\)
and its polynomial moments
through five vanish,
\(\sum_{\mathcal T}\ell_i/Q(c_i)=0\).
The Cauchy numerator over
the nine distinct labels
has degree at most one by
the zero moments through
six. Its value at \(\eta\)
must vanish by the last
identity and the fact
\(\eta\) is not a pole.
It is nonzero, so is
a nonzero scalar multiple
of \(Q\).
This proves (1) and makes
each individual exterior
pool nonzero, because
\(Q(c_i)\ne0\) and the hull
has simple roots.

If \(\eta\) is occupied,
(3) forces \(\rho=0\).
Thus \(w\) equals \(S_5(c)\)
except possibly at the one
or two exterior peers at
\(\eta\). At least one of
these deviations is nonzero
by the exact projection
rank. The row \(\ell\)
annihilates the deviation
because it annihilates both
\(w\) and \(S_5(c)\).
If only one exterior peer
occurs there, this forces
its individual \(\ell_i=0\).
Since \(b_i\ne0\), we have
\(D_5(\eta)=0\), and since
the exterior peers do not
belong to the hosts, this
is a root of \(P\).
The other eight labels
must all have nonzero
\(\ell\)-pools. Their first
seven moments vanish, so
their Cauchy sum has
constant nonzero numerator
over the monic hull of
those eight labels.
Restoring the physical
factor \(X-\eta\) to the
denominator gives (1).

If two exterior peers
occur at \(\eta\), there
are eight distinct
exterior labels.
All eight have nonzero
pooled \(\ell\)-reads.
Hence \(D_5(\eta)\ne0\),
and every other label
also avoids \(D_5=0\).
Their Cauchy sum again
has constant nonzero
numerator over the
monic eight-label hull.
The physical nine-site
hull has one additional
factor \(X-\eta\);
restoring that factor
gives exactly (1) with
the numerator \(Q\).
This proves all four
possibilities including
the cancellation and
the asserted exceptional
ranks. No unfixed clock
was reduced or assumed
distinct without the
actual local argument.

## 3. The two full ordinary Cauchy transforms

Let \(R(X)\) be the
ordinary scalar Cauchy
difference on the left
of the first identity
(2).
The ordinary rule and
fixed rule both have the
first twelve scalar
moments equal; the
literal endpoint weights
are their fixed values
by the full-image theorem.
The two \(d\)-peers'
pooled ordinary measure
is zero by section 1.
Multiplying \(R(X)\)
by \(D_5(X)\), polynomial
division of each Cauchy
term gives its pole
numerator \(b_iD_5(c_i)\)
and a polynomial part.
All polynomial parts
cancel because their
coefficients are ordinary
difference moments
of degrees at most four.
The fixed interior terms
and host terms have
zero pole numerator by
\(D_5=0\), and the
literal endpoints and
quadratic pooled terms
are canceled as just
shown. The remaining
terms are precisely
the exterior sum (1).
This proves the first
identity (2), even when
an exterior numerical
clock coincides with
a fixed node.

Similarly, multiplying
the actual weighted
\(v\)-Cauchy transform by
\(M_2\) leaves the pole
sum with individual
numerator \(b_i v_iM_2(c_i)\).
Its polynomial parts
cancel by the actual
zero scalar moments of
\(v\) of degrees zero
and one (pure grade three).
The pole sum is exactly
(1) by its support proof.
This gives the second
identity (2).

In particular, at either
host \(a=p,q\), where
\(H_9(a)\ne0\) and
both fixed roots are
simple, denote its
ordinary difference pool
by \(\Delta_a\) and its
weighted \(v\)-pool by
\(\mu_1(a)\).
The actual residues of
(2) give in all four cases
\[
 \Delta_a=\frac{\nu Q(a)}
                   {D_5'(a)H_9(a)},\qquad
 \mu_1(a)=\frac{\nu Q(a)}
                   {M_2'(a)H_9(a)}
                     =P(a)\Delta_a .
\]
Thus a zero weighted
host pool occurs exactly
when \(Q\) has its root
at that host; its
ordinary pooled weight
then equals the fixed
positive one.
If the pool is nonzero,
the earlier genuine local
cubic moments and triple
amplitude conclusions
apply with \(\mu_1=P\Delta_a\)
as above.

This establishes the stated
unified necessary Cauchy
structure; the remaining
physical chronologies
are not excluded here.
