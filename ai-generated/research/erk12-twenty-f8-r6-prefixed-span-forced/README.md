# Six truthful cubic reverse rows force the full prefixed word span

Take at most six strictly explicit old reverse rows over the
reals. Write \(L\) for their primitive matrix, \(c=L\mathbf1\)
for their clocks, and \(C=\operatorname{diag}c\). Suppose
an old cubic decoder \(D_R\) is true for all actual words
through length three in \(L,C\), and that the genuine
fourth-word excess span lies in
\(B_4=Y(Y-1)\mathbb R[Y]_{\le2}\). The endpoint excess
assumption is exactly the one in the
[quartic-source 20-stage splice](../erk12-twenty-f8-r6-quartic/README.md);
it requires both endpoint values at length four to be true.
Its primitive endpoint identities, or any scalar positivity
assumption, are not needed for this structural result.

Then there must be exactly six old rows, their actual
fourth-word excess span has rank at least two, and the true
combined fourth and clock-prefixed excess span is all of
\(B_5=Y(Y-1)\mathbb R[Y]_{\le3}\). In particular, declining
to impose a nominal full \(B_5\) does not open a weaker
chart with these actual word and stage hypotheses.
This is not a no-go on wider old banks, a lower-degree
decoder, or an old endpoint that is not true at fourth
word length.

## Low true kernel and a prefix rank bound

In this note the actual clock \(C\) acts on stage vectors
and the matching nominal action is multiplication by \(Y\).
An “excess” always means nominal polynomial minus the
decoder of the actual word. Put \(K=\ker D_R\) on old
stage vectors. The actual pure \(c^j\), \(0\le j\le3\),
are decoded as \(Y^j\), so the rank is four and there
are at least four distinct old clocks. The actual
zero-nominal combinations
\[
 d=Lc-c^2/2,\quad Cd,\quad e=L(c^2)-c^3/3,\quad f=Ld
\]
are all members of \(K\). Their restrictions to any
chronological prefix containing two distinct nonzero
clocks have rank at least two. To prove this, the first
nonzero clock \(u\) gives \(d=-u^2/2\ne0\).
If \(d,Cd\) restrict independently the assertion follows.
Otherwise the restricted \(Cd=ud\). If additionally
\(e,f\) were both proportional to \(d\), take the first
new nonzero \(v\ne u\) within the prefix. Its predecessors
have clocks \(0,u\), and the same is true of all
predecessors of its earlier \(u\)-labelled rows. At
those rows \(e=ud+u^3/6\), so proportionality forces
\(d=-u^2/2\) at every earlier \(u\) and zero at their
zero-clock peers. At the new \(v\), \(d=0\) and
\(f=-u(Lc)/2=-uv^2/4\ne0\), contradiction.

Consequently a width of five or fewer cannot support
this real cubic decoder with true words through
length three: its kernel would have dimension at
most one. At width six the four listed true defects
span the two-dimensional \(K\); the same prefix rank
conclusion holds even with repeated or zero internal
clocks. In particular their initial origin coordinate
vanishes.

## True fourth and clock-prefixed spans

Write \(V\subseteq B_4\) for the actual fourth-word
excess span and \(R(Y)=Y^4-D_R(c^4)\) for its
monic pure clock excess. The inclusions
\[
 D_R(CK)\subseteq V,\qquad D_R(LK)\subseteq V
\]
are genuine degree-four reads: multiply the displayed
low defect combinations by \(C\) or \(L\).
Their nominal expressions are zero, and they are
linear combinations of true words of length at most
four. Already paid shorter words have zero excess.
These inclusions land in the degree-at-most-three
part of \(V\).

Rank one is impossible even without a presumed
combined prefixed span. If \(V=\langle R\rangle\),
its degree-three part is zero, so \(K\) is invariant
under \(C,L\). The induced \(L\) on the four-dimensional
decoder quotient is nilpotent because the actual old
\(L\) is strictly lower triangular; thus its fourth
power vanishes. In particular \(D_R L^4\mathbf1=0\).
The nominal polynomial of \(L^4\mathbf1\) is \(Y^4/24\);
its true excess must be \(R/24\) by leading coefficients.
This forces \(R=Y^4\), contradicting \(R(1)=0\).
There is no rank-zero case due to the pure monic
fourth clock excess.

For a true fourth word \(W\), write its old stage vector
as \(p(c)+k\) with \(p=D_RW\), \(k\in K\). The decoder
of \(C p(c)\) is \(Yp(Y)-p_3 R(Y)\) by the pure clock
reads, and \(D_RCk\in V\). Thus the clock-prefixed
excess is \(Y\) times the old excess plus a member of
\(V\). Conversely each such \(Y\) multiple is
obtained modulo \(V\) by that true prefix. The actual
combined span is exactly
\[
                        V+YV .
\]
Using \(1-C\) instead of \(C\) gives the same space.
If \(V=B_4\), this is immediately \(B_5\).
If \(V\) has rank two, write \(V=\langle R,P\rangle\)
where \(P\) is its nonzero part of degree at most
three. The basis candidates for \(V+YV\) are
\(R,P,YR,YP\). The degree-five term \(YR\) is
independent. The only way \(YP\) can lie in
\(\langle R,P\rangle\) is if \(P\) is cubic and
divides \(R\) with a linear quotient. Since \(P\)
vanishes at both endpoints, the only weaker
combined-span case would be
\[
       V=Y(Y-1)(Y-s)\mathbb R[Y]_{\le1}
\]
for some real \(s\). This last case is impossible by
the following genuine old-row argument.

## Two distinct cubic primitive horizons need at least seven rows

For any common root \(h\) of \(V\), let
\(\ell_h=\operatorname{ev}_h D_R\).
On every old stage vector \(v=p(c)+k\)
the decoder of \(Cv\) equals \(Yp\) modulo \(V\).
For \(Lv\) the decoder is also \(I_Yp\) modulo
\(V\): the positive degrees up to two give the
truthful lower primitive, degree three uses the
actual fourth word \(Lc^3\), and \(D_R L k\in V\).
Consequently
\[
             \ell_h C=h\ell_h,\qquad
             \ell_h L=I_hD_R.
\]
The eigenrow is not zero, since \(\ell_h\mathbf1=1\).
As \(C\) is diagonal, its support lies on actual old
clocks equal to \(h\). A double common endpoint
root is impossible: differentiation of the decoder
formula for \(Cv\) would give
\(\ell'_h C=h\ell'_h+\ell_h\) for
\(\ell'_h(v)=(D_Rv)'(h)\); reading a coordinate
at the clock \(h\) forces its \(\ell_h\)-entry
to be zero, contrary to the support and normalization.
Thus the common-cubic alternative would have
\(s\notin\{0,1\}\), and two nonzero distinct
horizons \(s,1\) with these genuine site-supported
evaluation and cubic primitive reads.

For either horizon \(h\), its actual primitive
covector \(b_h=\ell_h L\) annihilates \(K\) and
pays
\[
             b_h c^j=h^{j+1}/(j+1)\quad (0\le j\le3).
\]
Its chronological support lies strictly before the last
old row on which \(\ell_h\) is nonzero. This includes
the case where \(\ell_h\) combines repeated old rows
at that clock, and does not assume its coefficients
are positive. The preceding rows must contain two
distinct nonzero clocks: a single nonzero \(u\)
would have \(u=2h/3\) from the first two moments
and \(u=3h/4\) from the next. The prefix kernel
rank is therefore two. With at most three earlier
rows, the \(K\)-annihilating covectors on that
prefix are at most one-dimensional and the initial
origin evaluation already spans them, with all
positive-degree moments zero. Hence neither
horizon's last active row can lie at or before
zero-based index 3. Their distinct supports place
the two last active rows at indices 4 and 5.

Call the earlier horizon \(h\), the later \(h'\).
Subtract a scalar multiple \(\gamma\ell_h\)
from \(b_{h'}\) to remove its coefficient on
row 4; this is possible by definition of the active
last row of \(\ell_h\). The resulting covector
is supported on the first four rows and annihilates
\(K\). The \(K\)-annihilating space on those
rows has dimension two, with the initial origin a
nonzero moment-invisible direction. Thus its
three positive-degree clock moments are
multiples \(\beta\) of those of \(b_h\), which
are nonzero. For \(j=1,2,3\) this means
\[
 \beta\, h^{j+1}/(j+1)+\gamma h^j
        =h'^{\,j+1}/(j+1).
\]
After dividing by \(h^j\), the left is affine
in \(j\) while the second finite difference
of the right is \(h'(h'/h)(h'/h-1)^2\ne0\).
This contradiction excludes the common-cubic
case without any assumption of distinct old
stage labels or increasing clock values.

The proof is purely symbolic. The weaker prefixed
span is thus unavailable in a strict six-row truthful
cubic old bank with exact endpoint fourth words.
It leaves the actual meanful rank-two full-span
construction problem open and supplies no new
ordinary stage upper or unrestricted lower bound.
