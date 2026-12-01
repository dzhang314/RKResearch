# Restored grade-eight rank and the complete double-active local-D2 obstruction

The precise result is a real, fixed-fold exclusion:
there is no ordinary order-fourteen tableau with the regular
eight-old decoder, twelve individually live late coefficients,
the literal restored lower block described below, exactly two
proper active old-copy overlaps, true \(D_0=D_1=0\), and true
\(D_2\) supported and nonzero at both of those physical overlap
coordinates. No assumption on repeats **away from those old
copy labels**, nonzero pooled diffuse height, nonzero pooled
scalar weights, or placement of the two overlaps is needed.
This does not exclude other twenty-stage DIRK14 architectures,
nor change the established width-18 order-13 result or the
[restored width-21 order-14 upper](../dirk14-twenty-one-restored/README.md).

## Literal old hypotheses and actual rooted annihilators

Use the pinned
[eight-old bank and degree-five decoder](../dirk13-two-free-copy-eight-bank/README.md)
at any of its regular real ratios. Use \(X=1-c\); the three
distinct old active-copy labels are \(1,a,b\), with \(a,b\)
nonzero. The old coefficient vector is supported on these
three copies, whose literal evaluation and integration agree
with the decoder on every old input. There is precisely
one actual late row at each of \(a,b\), no late row at \(1\),
and every other late label is outside these three.
Write \(B=(X-1)(X-a)(X-b)\).
Repeated labels outside the three old sites are arbitrary.

For an input vector \(v\), let \(D(v_O)\) be the old decoder
polynomial and \(ED(v_O)\) its evaluation at the late sites.
Let \(JD(v_O)\) be its forward primitive, from \(c=0\) in
physical \(c\). The literal late action is
\[
                A v\big|_L=JD(v_O)+N Z(v),\qquad
                Z(v)=v_L-ED(v_O),
\]
where the actual raw late block \(N\) is lower triangular
in forward chronology. The **literal** restored identity
is \(N\sigma=B^2\), where
\(\sigma=-(B^2)'(X)\) and both sides are evaluated on the
physical late rows. It is an explicit premise, not a claim
that every order-fourteen DIRK must have this restore.
The old decoder identities at the pinned bank imply
pure late stage profiles through size seven under this
restore: sizes through five have exact decoded polynomial
inputs; for the size-six child the only missing decoder
direction is the old \(\sigma\) line, whose primitive
\(B^2\) the literal restore pays. The three old active
copies also have pure profiles through size seven.
The verified regular old size-seven rank yields
\(Z_7=BP_3\), where \(Z_m\) spans the actual rooted
residuals through size \(m\), \(P_d\) means polynomials
of degree at most \(d\), and \(BP_d\) means their
**evaluations on all late physical coordinates**.

Let \(W_m=Z_m^\perp\). For \(m\ge7\), the actual bush
residual of degree \(m-1\) has nonzero leading coefficient,
vanishes at the three copies, and joins the previous band.
This gives \(BP_{m-4}\subseteq Z_m\). Stage multiplication
by \(X=1-c\) and prepending a unary root give, respectively,
\(X Z_m\subseteq Z_{m+1}\) and \(N Z_m\subseteq Z_{m+1}\):
after taking \(Z\), the difference from the displayed
expression is an evaluated polynomial of degree at most
six, vanishing at the copy labels by their literal
evaluation and integration. It is in the existing \(BP_3\).
Thus \(XW_{m+1},N^\top W_{m+1}\subseteq W_m\).

If ordinary order fourteen holds, the original scalar rule
is exact on \(P_{13}\). For the actual transpose defects
\[
          D_j=N^\top(wX^j)-wX^{j+1}/(j+1)
\]
one has \(D_j\in W_{13-j}\) in the grades used here.
To see this, for any rooted input \(\Phi\) of permitted
size, expand \(X^j=(1-c)^j\). The original ordinary
conditions on the unary-root-and-leaf decorations
and on leaf decorations of \(\Phi\) give the continuous
primitive identity
\(\sum b\,X^j A\Phi=\sum b\,X^{j+1}\Phi/(j+1)\).
Both families are within size fourteen. Substitute the
actual split \(Av|_L=JD+NZ\) and the literal old-copy
integration, and subtract the scalar identity for the
degree-five decoder and its degree-six primitive.
This gives exactly \(D_j^\top Z(\Phi)=0\), without
separate simplifying assumptions on the test \(D_j\).
Here and below \(w\) is the late weight vector and
\(b\) in a full weighted sum means the entire weight
vector, not the numerical overlap label.

## Exact restored grade-eight rank

The first reverse late row has \(X=0\) and zero self:
true \(D_0=D_1=0\) give its only normalized self tap
both \(X\) and \(X^2/2\) after multiplication by \(X\).
There are at least five distinct off labels.
Otherwise the original scalar rule has at most seven
numerical sites, including \(0\) and \(1\). The polynomial
\(X(1-X)\) times the square of the hull of all the other
sites has degree at most twelve, vanishes on all
weighted sites, and has strictly positive integral on
\([0,1]\). This contradicts its real exact scalar rule,
regardless of any signed or zero pooled weights.
Thus evaluated \(BP_3,BP_4\) have dimensions four and
five. The argument below uses just this distinctness,
not distinct physical rows.

The actual size-eight case split gives
\(Z_8=BP_4+N(BP_3)\).
A size-eight tree either has all children of size at most
six (pure primitive children, yielding a polynomial in
the band), or is unary on a size-seven child (the actual
\(N Z_7\) term plus a polynomial in \(BP_3\)).
The bush gives the new degree-seven band direction.
Conversely, unary size-eight inputs on the old size-seven
span give all of \(N(BP_3)\) modulo the band.

Suppose \(p\in BP_3\) and \(Np=q\in BP_4\), represented
by their corresponding polynomials. Put
\(\mathcal J p(X)=\int_X^1 p(t)\,dt\).
For each \(0\le j\le6\), the actual \(D_j^\top p=0\)
and the original scalar rule give
\[
 \int_0^1 X^j q(X)\,dX
     =\frac1{j+1}\int_0^1 X^{j+1}p(X)\,dX
     =\int_0^1 X^j\mathcal Jp(X)\,dX .
\]
The old active copies contribute zero to the first
two polynomial tests by their \(B\)-factor; their
respective degrees are at most \(13\) and \(13\).
The continuous last equality is integration by parts,
with \(\mathcal Jp(1)=0\). Both \(q,\mathcal Jp\)
have degree at most seven and vanish at \(1\).
Consequently \(r=(q-\mathcal Jp)/(X-1)\) is degree at
most six. Testing with \(r\) gives the exact **negative
square**
\[
                       \int_0^1(X-1)r(X)^2\,dX=0 .
\]
It is strictly negative for any nonzero real polynomial
\(r\); hence \(q=\mathcal Jp\) as polynomials.
This argument depends on the real integral, not on
positivity of the discrete weights.

The two additional contacts \(\mathcal Jp(a)=
\mathcal Jp(b)=0\) leave exactly two dimensions in
\(BP_3\). The two integrals of \(B\) times \(P_1\) over
the intervals between consecutive ordered roots of
\(B\) are independent: each \(B\) has strict constant
sign on its interval, and its two weighted
barycenters lie strictly in disjoint intervals.
Thus the contact rows are independent already on
\(BP_1\). The contact space is visibly spanned by
\(\sigma=-(B^2)'\) and \(\tau=-(X B^2)'=X\sigma-B^2\):
their degrees are five and six, and their primitives
are \(B^2,XB^2\).

The kernel of \(BP_3\xrightarrow{\,N\,}
\mathbb R^{12}/BP_4\) contains the restored \(\sigma\).
It **cannot** also contain \(\tau\).
At the first forward late row not at a \(B\)-root,
all previous \(\sigma,\tau\) input entries vanish.
Its diagonal \(d\) would obey
\(d\sigma=B^2\) and \(d\tau=XB^2\) at its actual
clock, so \(dB^2=0\); but \(B^2\ne0\) forces
\(d\ne0\) by the first equality. Thus the kernel
is exactly the one restored line, and
\[
                   \dim Z_8=5+3=8,\qquad \dim W_8=4 .
\]
The rank identity itself works with any number of
late rows satisfying the same distinct-group and old
hypotheses, replacing \(4\) by that number minus \(8\).

## Local double-active consequences of rank four

Set \(H=D_2,\ S=N^\top H,\ T=N^\top(XH)\).
By the true grade placements, \(H\in W_{11}\),
and \(XH,S\in W_{10}\), \(T\in W_9\). The two
actual overlap axes \(e_a,e_b\) are in \(W_{10}\),
because \(H,XH\) span them (both entries live and
\(a\ne b\)). Call a vector **pure** off the axes if
its sum over every numerical off label is zero.
An off vector with a nonzero sum projection in
\(W_m\) needs at least \(m-2\) supporting groups,
by the actual \(BP_{m-4}\) moments and distinct
Vandermonde rank. In particular for a diffuse
\(V\in W_9\), its two pads \(V,XV\) project
independently. A diffuse \(S\) would similarly give
three pads independent of the axes in \(W_8\),
which has only four dimensions. Thus \(S\) is pure.
It also cannot have nonzero coordinates at more
than two different off numerical labels since its
three physical pads would again be independent.

From here use reversed physical chronology and the
actual weighted reverse matrix
\(\widehat A_{ij}=w_jN_{ji}/w_i\) after reversing
both indices; the assumed live individual weights
make this legitimate. Write \(s=S/w,\ t=T/w\)
as height vectors, and \(h_a,h_b\) for the two
nonzero \(H/w\) values. The two actual overlap
taps at each off row are fixed linear combinations
of \(s_i,t_i\): solve
\(h_a\widehat A_{i,a}+h_b\widehat A_{i,b}=s_i\)
and
\(a h_a\widehat A_{i,a}+b h_b\widehat A_{i,b}=t_i\).
On off taps write \(Jp(v)=\int_0^v p(t)\,dt\).
All scalar defects \(D_j/w\) are the deviations
from these reverse primitive moments.

### Nonzero off S: two support labels still cannot supply the first pure row

If \(S\) has a nonzero off component, every
\(W_9\) vector is pure off the axes. Otherwise its
two independent diffuse pads together with the
two axes and pure \(S\) would yield five vectors
in \(W_8\).
The off dimension of \(W_9\) is one or two.
If one, \(XS\in W_9\) forces the off \(S\)
support to one numerical label.
If two, \(W_9=W_8\), so multiplication by \(X\)
preserves it. For each numerical late label \(u\),
the idempotent
\[
                  \prod_{v\ne u}\frac{X-v}{u-v}
\]
over the finite distinct late labels projects
onto exactly that coordinate group and preserves
the subspace. Thus its two off dimensions are
localized to at most two numerical groups, each
one-dimensional if both exist.

Choose the first proper off row \(x\ne0\) in
reverse chronology at which **every** \(W_9\)
value is zero; it exists by the distinct count.
There its overlap taps vanish and true \(P_4\)
scalar integration holds, since \(D_0,D_1,D_2\)
are zero off the local axes and \(D_3,D_4\) are
in \(W_9\). Every earlier proper off coordinate
belongs to an actual off support group of \(W_9\).
If such a pure row reads only origin, self and
one other distinct proper label \(z\), the
polynomial \(t(t-x)(t-z)^2\) has zero taps and
nonzero oriented integral, by its strict sign
between \(0,x\). This also covers fewer sites
by adding a dummy \(z\).
Hence the only possibility is two distinct
nonzero support labels \(u,v\), neither equal
to \(x\), with each pooled scalar tap nonzero.
Each is necessarily a one-dimensional \(W_9\)
group, with \(W_9=W_8\).

On row \(x\), both actual \(\widehat A s\) and
\(\widehat A(Xs)\) are zero: their transpose
vectors belong to \(W_9\) and \(W_8=W_9\),
respectively. No overlap term enters.
Thus the sum of the actual tap times \(s\)
is separately zero on each of \(u,v\).
Pick a group where \(S\) is live, say \(u\).
Every earlier height at \(u\) is nonzero:
an earlier zero there would make the entire
one-dimensional \(W_9\) group vanish on that
row, contradicting the first pure proper choice.
Since the pooled scalar tap at \(u\) is nonzero,
the zero marked sum requires two earlier actual
\(u\)-heights to differ. At those same-label
rows, all overlap, \(D_3\) and \(D_4\) coefficients
per unit \(s\) agree, by the one-dimensional
group. The true \(P_4\) off scalar action on any
fixed polynomial therefore has common form
\(Jp(u)+s_i K_u(p)\).
For \(p=t(t-u)(t-v)^2\) all available off taps
are zero (only the three numerical labels
\(0,u,v\) can have occurred).
Subtracting across the two unequal heights gives
\(Jp(u)=0\), contradicted by strict oriented sign.
This closes nonzero off \(S\) for **all** off
multiplicities and placements.

### Zero off S: the remaining T cases

If \(T\) is also zero off, all overlap taps on
the first proper off row vanish. Exact degree
two on origin and self alone is impossible.

If \(T\) is diffuse, its two pads and the axes
fill \(W_8\); the \(X\)-pad comparison on at
least seven projected sites gives \(W_9\) off
exactly one direction \(T\).
If \(T\) is nonzero pure instead, the same
dimension count as for pure \(S\) forbids
any diffuse \(W_9\) direction. With off
dimension one, it again equals \(T\).
In either one-direction case \(D_3,D_4\)
are constant multiples of \(T\) off the axes.
The true off scalar action through degree four
is therefore \(Jp(v)+t_i K(p)\) with \(K\)
independent of output clock, since \(s=0\).
Let \(x,y\) be the first two **distinct proper**
off labels in reverse order. At \(x\) one has
\(t_x\ne0\), otherwise origin and self would be
the only scalar sites. Normalize \(x=1\).
Testing \(C=t(t-1),tC,t^2C\) at \(x\)
gives \(K\)-values \(1/(6t_x),1/(12t_x),1/(20t_x)\).
At the first appearance of \(y\), test the
actual hull \((t-y)C\) and its \(t\)-pad; the
exact eliminated determinant is
\(y^3(y-1)^3/(120t_x)\ne0\).
Any repeats at origin or \(x\) leave this scalar
argument unchanged.

The last case is nonzero pure \(T\) with
\(\dim W_9=4\). Then \(W_9=W_8\), and as before
spectral projection localizes its two off
dimensions to at most two numerical labels.
Outside them all actual off scalar rows are
pure **through degree five**, because \(D_5\in
W_8=W_9\), and have zero overlap taps.
The first proper label \(x\) outside the supports
must have two distinct nonzero support labels
\(u,v\) already available, by the degree-four
endpoint-square test. Its genuine scalar tests
on \(C=t(t-u)(t-v)(t-x)\) and \(t C\) are now
zero; after \(x=1\) normalization the two
proper donors are forced by
\(C=t(t-1)(t^2-t+1/5)\) (the monic quadratic
orthogonal to \(1,t\) with weight \(t(1-t)\)).
There is a second distinct proper off label \(y\)
outside the two supports, since there are
at least five distinct off labels including zero.
Its only distinct available scalar donors are
among \(0,u,v,1,y\). On their degree-five hull
its required pure integral is
\[
                       J((t-y)C)(y)=-y^3(y-1)^3/30\ne0 .
\]
This closes the last case.

Thus the regular **restored** 8+12 two-overlap
local-\(D_2\) frame is impossible at ordinary order
fourteen. The longer earlier packets remain valid
independent exact fixtures/tests in their own
scopes. Nothing here rules out another old bank,
nonlocal \(D_2\), a nonzero \(D_1\), a different
restoration, or arbitrary width twenty.

## Replay

Run python3 -B replay.py with SymPy, compare with expected.txt,
and verify SHA256SUMS. The replay checks the polynomial
generators, causal diagonal algebra and the two primitive
eliminants; the real dimension, positivity and chronological
arguments above are independent exact proofs.
