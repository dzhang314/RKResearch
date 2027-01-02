# Negative coefficients on few clocks do not remove the width barrier

The [cubic-log width bound](NONNEGATIVE-STAGE-COMPLEXITY.md) survives a bounded number
of abscissae carrying negative Runge–Kutta coefficients. If only the output
weights are signed, the bound applies at order \(p-2e\), where \(e\)
is the number of such abscissae.
For a complementary magnitude bound with bounded nonnegative $A$ and sparse rows, see [quantitative signed row sparsity](QUANTITATIVE-SIGNED-ROW-SPARSITY.md). The restriction here concerns **distinct clocks**, not the number or
sizes of negative entries. It is a lower bound, not a construction
of a fast nearly nonnegative method.

Let \(E\) be the set of clocks of rows of \(A\) that have a negative
entry, and \(F\) the set of clocks of negative output weights, excluding
\(E\). Put \(d=|E|\), \(e=|F|\), and \(p_*=p-2e\). These sets can
be taken after deleting stages unreachable from a nonzero output
weight along nonzero taps: that deletion changes no rooted output.

* If \(A\ge0\), set \(n=\lfloor p_*/8\rfloor\). For \(n\ge512\),
  the original bound holds with \(p_*\) in place of \(p\):
  \(s\ge n\lfloor\log_{16}n\rfloor\lfloor n/20\rfloor
  (1+\lfloor n/64\rfloor)\).
* In general put \(N=\lfloor p_*/8\rfloor\) and
  \(L=\lfloor N/[2(d+1)]\rfloor\). If \(L\ge512\), then
  \[
  s\ge
    \bigl(L\lfloor\log_{16}L\rfloor\lfloor N/20\rfloor-d\bigr)
    (1+\lfloor L/64\rfloor).
  \]
  This is \(\Omega(p_*^3\log(p_* /(d+1))/(d+1)^2)\) uniformly in
  the stated regime.

Both statements hold over any ordered field, with no triangularity
assumption. In particular, width \(O(p^{3/2})\) would require
\(\Omega(p^{3/4}\sqrt{\log p})\) distinct clocks in \(E\cup F\).
With \(A\ge0\) it would require
\(e\ge p/2-O(\sqrt p/(\log p)^{1/3})\). For the first inversion,
\(e\ge p/4\) or \(d\ge p^{7/8}\) suffices immediately; otherwise
\(p_*\ge p/2\) and \(\log L\gtrsim\log p\), so the mixed bound
gives \((d+1)^2\gtrsim p^{3/2}\log p\). For the second, if
\(p_*\le p^{1/4}\) the conclusion is immediate, and otherwise
\(p_*^3\log p\lesssim s\).

## Which order conditions survive the masks?

Write \(\mathbf c=A\mathbf 1\), \(C=\operatorname{diag}(\mathbf c)\), and let
\(P(X)=\prod_{z\in E}(X-z)\), \(R(X)=\prod_{z\in F}(X-z)\).
Use \(D=P(C)^2\) and the filtered rows
\begin{equation}
 \mathbf w_k^\top \coloneqq \mathbf b^\top R(C)^2D(AD)^k.
\end{equation}
The initial row is nonnegative, and every subsequent row is
nonnegative because each surviving row of \(A\) is nonnegative.
In particular, a positive tap from the support of \(\mathbf w_k^\top\)
lands in the next support whenever its donor clock avoids \(E\).
The initial support has a positive clock:
\(\mathbf b^\top R(C)^2 D\mathbf c\) is the paid polynomial integral of
\(X R(X)^2P(X)^2\), and is strictly positive. To see this in any
ordered field, use a sufficiently large exact Gauss rule in its
real closure, with more interior nodes than roots of \(RP\).

For a positive clock on the support of \(\mathbf w_k^\top\), the **original**
row is a nonnegative normalized quadrature. It has exact moment
of degree \(r\) if
\[
        2e+2d(k+1)+k+2r+3\le p.
\]
Indeed square the primitive defect
\(A\mathbf c^{\odot r}-\mathbf c^{\odot(r+1)}/(r+1)\) componentwise and
prefix \(\mathbf w_k^\top\). Each monomial \(C^j\) in a mask attaches
\(j\) leaves, and each \(A\) adds a unary root. The exact-flow
reference is still zero, giving the square identity at the
displayed cost. Since \(\mathbf w_k^\top\ge0\), the defect vanishes
at each active stage. This uses only time-dependent ODEs
quadratic in state: take \(u'=t^r\), then the squared defect
\((u-t^{r+1}/(r+1))^2\), followed by \(k\) linear integrators,
multiplying each relevant derivative by the time monomial of
its mask term. Start at zero and sum the paid monomial tests.

When \(A\ge0\), only the output mask is needed. The supports of
\(\mathbf w_k^\top\) propagate through all positive taps, and the paid
tall moment with the initial mask is
\(\int_0^1 X^{k+1}R(X)^2\,dX/(k+1)!>0\).
Thus the original packing proof applies unchanged at \(p_*\).

## Masked localization and disjoint lanes

For the mixed bound, every needed support has donor degree
\(2N-4\): for \(k\le2L+1\) the additional budget after \(2e\) is
at most \(4N+(2d+1)(2L+1)+2d-5\le6N+4(d+1)\le8N\).
One strengthened form of the three-root localization suffices.
In a normalized interval with \(d+3\) Gauss nodes, let \(u,v\)
be the outer two of a chosen \(d+3\). Let \(H\) be the product
over the Gauss nodes *not* chosen. At a row of clock \(x>0\),
test
\[
                  (X-u)(v-X)H(X)^2P(xX)^2.
\]
Its degree is still \(2N-4\): omitting the extra \(d\) nodes
makes room for the mask. Its Gauss integral is positive because
at least one of the \(d+1\) chosen interior nodes avoids the
\(d\) forbidden ratios. It is nonpositive outside the interval
and zero at every forbidden ratio. Thus there is a positive tap
inside, to a clock not in \(E\). The sign test works in the field's
real closure; the Gauss data lie in its ordered real-algebraic
subfield and the mask uses the actual tableau clocks.

Here are the changes to the unmasked clock packing. Let \(M_k\)
be the least positive clock on the filtered support, \(0\le k<L\).
Write \(h=\pi/N\). The angular bins from \(h\) to \((d+4)h\)
give \(d+3\) Gauss roots in \((0,64(d+1)^2/N^2)\). Its clean
donor ensures \(M_{k+1}<64(d+1)^2 M_k/N^2\le16 M_k/L^2\),
so the next minimum exists. For each \(a=16^{-j}\ge1/L\) with
\(j\ge1\), choose a clean center \(y\in(a,2a)M_k\) by the
same test: angular width is at least \(1/\sqrt{2L}\), bigger than
\((d+3)h\le3\pi/(2L)\).

At each center keep the original midrange bins at resolution \(N\):
for \(a_i=1/4+10i/N\), \(0\le i<\lfloor N/20\rfloor\),
the bin \((a_i,a_i+8/N)y\) supplies a seed. Its lane
\((a_i-1/N,a_i+8/N)y\) can contain a path of
\(\ell=\lfloor L/64\rfloor\) near-right-endpoint taps, using
the original interval \((1-64/N^2,1)\): the total fall is
at most \(64\ell y/N^2\le y/N\).
Discard any lane containing a clock of \(E\) **before** selecting
its seed and path. Then every chosen tap stays in the lane and
lands in filtered support, so the ordinary unmasked tests suffice
for the seed and all path edges. The last endpoint is at depth
\(k+2+\ell\le2L+1\).

The lanes at one center are disjoint, and all lie in
\((aM_k/8,2aM_k)\). These groups are disjoint at different
powers of 16, and belong to disjoint bands \((M_{k+1},M_k)\),
since \(a\ge1/L\) and \(L\ge512\). Consequently at most \(d\)
lanes were discarded globally. Counting \(1+\ell\) distinct
clocks in every remaining lane proves the bound.

## Placement of signed coefficients

For output-only masking, take any polynomial \(W\) for which
\(\mathbf v_0^\top=\mathbf b^\top W(C)\) is nonnegative with a positive
clock in its support. Its degree replaces the cost \(2e\) in the paid
square tests. While propagation is nonnegative, the small-node
localization supplies each subsequent positive minimum.

**Sign changes in the output.** Let \(G\) be the monic product of
\(X-z\) over the \(h\) clock labels carrying both positive and negative
output weights. At each remaining active label \(x\), let \(s(x)\)
be its output sign. In increasing clock order, let \(v_G\) count the
sign changes of \(s(x)\operatorname{sgn}G(x)\).
The least degree of a nonzero mask that makes every output weight
nonnegative is
\begin{equation}
 \delta \coloneqq h+v_G.
\end{equation}
Any such mask is \(GQ\). Choose one label from each run of the
adjusted signs. On those \(v_G+1\) labels, the Lagrange formula for
the degree-\(v_G\) coefficient of \(Q\) is a sum of terms with the
same weak sign: the evaluation signs alternate, as do the denominator
signs. If \(\deg Q<v_G\), that sum vanishes, so \(Q\) vanishes at
every chosen label, which is impossible. If there are no pure
labels, divisibility by \(G\) already proves the lower bound.
One midpoint factor per adjusted change and an overall sign attain
the bound while keeping every pure label. In particular \(\delta\le 2h+v\),
where \(v\) counts changes of the unadjusted signs. A mixed label
between two pure labels of opposite sign costs one factor rather than
three when these are the only active labels. A consecutive negative
block at distinct clocks still costs at most two orders.

If there is a positive pure-sign clock, this mask gives the bound for
\(A\ge0\) at order \(p-\delta\), and can also be used in the first
reachable signed row bound below. To ensure such a clock exists
without assuming \(A\ge0\), let \(m\) count the mixed labels in
\((0,1)\). It suffices that \(p\ge\delta+m+2\).
Suppose instead that all pure labels are nonpositive. Then the
midpoint roots are also nonpositive. Multiply \(GQ\) by one extra factor for each mixed
label in \((0,1)\), and choose the sign of the resulting polynomial
\(T\) to make it nonnegative on \((0,1)\). The surviving terms
\(b_i T(c_i)\) all have the same sign because the extra factors have
constant sign on the pure labels. If this sign is negative or there
are no surviving terms, the quadrature identity for \(T\) contradicts
its strictly positive integral. If the sign is positive, the identity
for \(XT\) gives the contradiction. Both identities are paid by the
stated order, and the strict positivity follows from exact Gaussian
quadrature in the real closure as above. For \(A\ge0\), no positive
pure label would mean that the only possible pure label is \(0\);
then \(v_G=0\), and \(p\ge h+m+2\) suffices. The worst-case
threshold \(2h+2\) is sharp: a left Gauss–Radau output rule at order
\(2h+1\) has zero and \(h\) positive nodes; splitting each positive
weight into opposite signs at the same clock leaves only zero pure.
In the other direction, split only the lowest \(h=\lceil p/2\rceil<p\)
nodes of a \(p\)-node Gauss output rule at order \(p\). The surviving
positive clocks are all to the right of the mixed clocks, so the mask
costs \(h\) rather than \(2h\); the improved cubic-log bound applies
for large \(p\) even though \(p-2h\le0\).
These are realizable patterns for explicit RK: before splitting the
output weights, recursively give each clock \(x\) a donor rule scaled
to \([0,x]\). At the last level only constant donors are needed,
so use a single origin stage there. Induction on the remaining tree
order gives exact elementary weights through order \(p\).
The two copies of a split stage need not have identical rows:
scaled Gauss rules with \(p\) and \(p+1\) nodes agree through the
required order but differ on the square of the \(p\)-node nodal
polynomial.

**First reachable signed row.** For any such output mask set
\(N=\lfloor(p-\deg W)/8\rfloor\), and let \(H\) be the first depth at
which a row with a negative entry is reachable from its support by
nonzero taps. Before that depth the traversed rows are nonnegative.
For \(N\ge512\) and \(H\ge3\) put
\(L=\min(N,\lfloor(H-1)/2\rfloor)\), or \(L=N\) if no such row
is reachable. Then
\[
 s\ge L\lfloor\log_{16}N\rfloor\lfloor N/20\rfloor
                (1+\lfloor L/64\rfloor).
\]
In the original packing use \(L\) layers and \(\lfloor L/64\rfloor\)
path edges, leaving the clock bins at resolution \(N\). The last
endpoint has depth at most \(L+1+\lfloor L/64\rfloor\le2L\), so
all tested rows are still nonnegative. Thus when \(\deg W=o(p)\),
width \(O(p^{3/2})\) requires reaching a signed row within
\(O(p^{1/4}/\sqrt{\log p})\) taps.

**A few labels can cover many negative taps.** Let \(E\) instead be
any set such that every negative \(a_{ij}\) has \(c_i\in E\) or
\(c_j\in E\). Keep \(d,e,N,L,D\) as in the mixed bound. Since
\(DAD\ge0\), the filtered rows remain nonnegative and the same
moment budget holds, though an active row may have negative taps
into \(E\). The masked sign test vanishes at these targets, so
its outside contributions are nonpositive even in this case.
Use this test at every localization and run the original packing
with bins at resolution \(L\): each bin contains three angular
windows of length \(\pi/L\), hence at least \(6(d+1)\) of the
\(N\) Gauss nodes, enough for the \(d+3\)-node test. For
\(L\ge512\) this gives
\[
 s\ge L\lfloor\log_{16}L\rfloor\lfloor L/20\rfloor
                (1+\lfloor L/64\rfloor).
\]
For example, arbitrarily many signed rows still obey the cubic-log
lower bound if their negative taps all lead to the same clock
and the output has only a bounded number of negative clocks.

The unfiltered square argument can fail. Add two identical stages at clock \(x>0\),
each tapping only an explicit origin; both have \(A\mathbf c=0\) and nonzero degree-one
primitive defect. We can give these stages opposite output
weights, or tap them with opposite coefficients from one
positive-weight stage, putting the two new stages before this stage
in the explicit case. In either case every original output
is unchanged, but the respective unfiltered row of weights
\(\mathbf b^\top\) or \(\mathbf b^\top A\) has signed contributions on stages
whose defect is nonzero.

This is a written proof, not a Lean certificate.

## A mask on the target abscissa can preserve the packing grid

A sign restriction on the taps into each abscissa can replace the
count of signed clocks. In particular, with nonnegative output
weights and \\(a_{ij}c_j\\ge0\\), the number of distinct negative
abscissae need not enter the stage bound.

Let \\(S\\) be a retained set of physical stages in an order-\\(p\\)
tableau over an ordered field. Suppose an output mask \\(W\\) of
degree at most \\(m\\) gives nonnegative weights
\\(\\mathbf w_0^{\\mathsf T}\\coloneqq\\mathbf b^{\\mathsf T}\\!W(C)\\)
supported on \\(S\\), and \\(\\int_0^1 X(1-X)W(X)\\,dX>0\\).
Let \\(D(X)=a+bX+eX^2\\) be nonzero, of degree \\(q\\le2\\), with
\\(D(0),D(1)\\ge0\\) and \\(e\\le0\\). Assume that for \\(i\\in S\\)
the effective tap \\(a_{ij}D(c_j)\\) is nonnegative for all \\(j\\)
and zero for \\(j\\notin S\\). If \\(N\\ge512\\), \\(8^J\\le N\\), and
\\(m+(6+2q)N+3q\\le p\\), then
\\[
 |S|\\ge (2N+1-\\lfloor N/2\\rfloor)(J+1)
                 \\lfloor N/64\\rfloor(\\lfloor N/2\\rfloor+1).
\\]
No assumption of order is made about a principal subtableau on \\(S\\).

**Keep the same intervals.** For any rational interval \\((l,r)\\)
of the unsigned grid, take the two real roots \\(u<v\\) supplied there
by the degree-\\(N\\) unit orthogonal polynomial \\(F\\). Put
\\(B=F/((X-u)(X-v))\\). For each weight \\(H\\) among \\(X,1-X,X(1-X)\\),
\\[
 \\int_0^1 H(X)(X-u)(v-X)B(X)^2\\,dX=-\\int_0^1 F(X)H(X)B(X)\\,dX.
\\]
This is zero for the two affine weights by orthogonality.
For \\(H=X(1-X)\\), subtracting \\(-(X-u)(X-v)\\) from \\(H\\)
leaves an affine polynomial, so the mass is \\(\\int_0^1 F^2>0\\).
The ordinary extension from \\((u,v)\\) to \\((l,r)\\) only needs the
inner mass nonnegative. Indeed
\\((v-u)(X-u)=(X-u)^2+(X-u)(v-X)\\), and likewise for \\(v-X\\);
expanding \\((X-l)(r-X)\\) now gives a strictly positive weighted
mass on the larger interval for all three \\(H\\). One rational
approximation of \\(B\\), with degree at most \\(N-2\\), preserves
the three strict inequalities. This gives rational positive moments
also in any ordered coefficient field, without approximating \\(D\\)
or the tableau.

**Pay for the target mask once at each step.** Take
\\(\\mathbf w_{k+1}^{\\mathsf T}=\\mathbf w_k^{\\mathsf T}\\! A D(C)\\).
The effective taps make these rows nonnegative and supported
on \\(S\\). The initial \\(X(1-X)\\) moment gives an active clock
strictly between zero and one. At such a clock \\(c_i\\) in depth
\\(k\\), the usual paid square gives normalized donor nodes \\(c_j/c_i\\)
and exact raw weights \\(a_{ij}/c_i\\) through degree \\(R\\) if
\\(m+k(q+1)+2R+3\\le p\\). Test with
\\(D(c_iX)(X-l)(r-X)B^2\\), of degree at most \\(2N-2+q\\).
The identity
\\[
 D(c_iX)=D(0)(1-X)+D(c_i)X-e c_i^2 X(1-X)
\\]
expresses its mass as a nonzero nonnegative combination of the three
strict moments. Outside the interval the effective summands are
nonpositive, so there is a strictly positive effective tap into
the interval. Its target lies in \\(S\\) and is active at depth
\\(k+1\\). The same grid therefore applies with no excluded lanes.
Its last parent depth is \\(2N+1\\); putting \\(R=2N-2+q\\) in the
paid-square budget gives exactly \\(m+(6+2q)N+3q\\).

For \\(D=X\\) this applies when incoming taps have the sign of the
target abscissa, with no restriction on the number of negative
target labels. The opposite exterior is handled by \\(D=1-X\\).
For a block with entrywise nonnegative interior taps and departing
taps at just two exterior abscissae \\(z_-\\le0\\) and \\(z_+\\ge1\\),
one may take \\(D=(X-z_-)(z_+-X)\\) if retained clocks lie between
them. The output mask must still satisfy its separate sign and
support requirements.

The first sign pattern is not vacuous. In a positive donor
quadrature, insert small negative taps to any prescribed finite
collection of distinct negative abscissae. Interpolate their moment
contributions on sufficiently many interior positive-weight nodes and
adjust just those weights; they stay positive by making the new taps
small. Recursively realize the donors by quadratures scaled by their
own abscissae, with negative taps to negative nodes in a negative row.
A final zero-abscissa donor has no sign constraint. The ordinary
elementary-weight induction for quadrature realizations preserves the
order. In one exact rational order-five replay, 391 stages suffice
and the negative incidences include a complete bipartite graph on
five distinct source and five distinct target abscissae. This
example checks the sign hypothesis and all 17 order conditions
through order five, not the large-\\(N\\) packing floor.

In the exact order-five construction above, also inserting negative
taps to the five target abscissae \\(1+i/40\\), \\(1\\le i\\le5\\),
gives a two-sided 566-stage example. Using normalized donor nodes
at most \\(7/8\\) keeps the children of those right-exterior clocks
strictly below one. All 17 order conditions through order five
still hold, and \\(D=X(1-X)\\) makes the effective taps nonnegative.
No nonzero affine mask with nonnegative endpoints can do this:
it would have to be nonpositive at both a negative and an
above-one abscissa, forcing it to vanish throughout \\([0,1]\\).

The concavity hypothesis is substantive at the two-root resolution.
For \\(N=2\\) both roots of \\(X^2-X+1/6\\) are in \\((1/5,4/5)\\), but
the convex sign-fixed mask \\(D=(X+1/100)(X+1/50)\\) gives
\\(\\int_0^1 D(X)(X-1/5)(4/5-X)\\,dX=-101/31250\\).
No nonzero constant square fixes that test. Thus general sign-fixed
masks require a different interval estimate; the rank-only mask
argument cannot simply be reused for donor hits.

The affine and concave-quadratic theorem is
[formalized in Lean](../../lean/RKCert/ReviewedNative/ConcaveClockPacking.lean)
and checked on 4.34.1 and 4.36.0. It uses the same geometric
count as the nonnegative theorem. The
[typed audit](../../lean/AuditConcaveClockPacking.lean) checks both
sign filters and the \\(p=4099,N=512,J=3\\) affine case, giving
6,324,256 stages under its stated sign hypothesis.

## Arbitrary mask degree at higher witness degree

There is a degree-dependent alternative to the concavity
assumption. Keep the same retained set, output mask of degree
at most \\(m\\), starting moment, and effective link conditions.
Suppose \\(D\\ne0\\) has degree at most \\(q\\) and is nonnegative on
the unit interval of the coefficient field. For grid parameter
\\(G\\ge512\\), \\(8^J\\le G\\), define the number of selected roots
and the degree of the witness polynomial by
\\[
 t\\coloneqq\\left\\lceil\\frac{q+3}{4}\\right\\rceil,\\qquad n\\coloneqq tG .
\\]
The same stage count at parameter \\(G\\) applies if
\\[
 p\\ge m+[4t+2(q+1)]G+3q+8-8t.
\\]
Only the degree of the localization witness changes; its intervals
and the geometrical count do not.

**More roots in each old interval.** Each of the two rational
bins in each grid interval has length \\(L\\). The table bounds
\\(21x(1-x)/(G^2L^2)\\) on the two bins:

| Interval family | The two bounds |
| --- | --- |
| Left endpoint | \\(504/529,\\ 1323/1444\\) |
| Right endpoint | The reflected left bounds |
| Scale | \\(1071/2048,\\ 1449/2048\\) |
| Seed | \\(7/12,\\ 7/12\\) |

For the endpoint bins use \\(x(1-x)\\le x\\) at their upper
endpoints \\(24/G^2,63/G^2\\), with widths \\(23/G^2,38/G^2\\).
For the scale bins the upper endpoints are \\(17s/12,23s/12\\),
the common width is \\(s/3\\), and \\(G^2s\\ge512\\).
The seed interval is \\((h,h+8/G)\\), with \\(0\\le h\\le h+8/G\\le1\\).
Its bins have width \\(3/G\\), so \\(x(1-x)\\le1/4\\) suffices.
All four bounds are at most \\(24/25<(49/50)^2\\).
Divide each old bin into \\(t\\) equal parts and trim \\(1/100\\)
of each part's width at both ends. At degree \\(n=tG\\), every
new bin of width \\(49L/(50t)\\) satisfies the original Sturm
comparison inequality \\(21x(1-x)\\le n(n+1)(49L/(50t))^2\\).
Thus the unit orthogonal polynomial of degree \\(n\\) has
at least \\(2t\\) distinct roots inside the old open interval.

**A positive rational quadrature on the selected interval.**
Write \\(d=2t\\), select \\(d\\) roots \\(u_i\\) of the unit orthogonal
polynomial \\(F_n\\) in the interval, and put
\\(Z=\\prod_i(X-u_i)\\), \\(B=F_n/Z\\), \\(H=(X-l)(r-X)\\).
For \\(\\deg P\\le 2d-1\\), dividing \\(P\\) by \\(Z\\) gives a
remainder of degree \\(<d\\). The discarded term times \\(B^2\\)
is \\(F_n\\) times a polynomial of degree \\(\\le n-1\\), so it
integrates to zero. Interpolate the remainder at the \\(u_i\\).
The resulting quadrature weights for \\(\\int B^2 P\\) are
\\(\\omega_i=\\int B^2\\ell_i=\\int(B\\ell_i)^2>0\\), by applying
exactness to the square of each cardinal polynomial \\(\\ell_i\\).
In particular, since \\(q+2\\le2d-1\\), the form \\(\\int HEB^2\\)
agrees through degree \\(q\\) with the discrete measure having
weights \\(\\omega_iH(u_i)>0\\).

Split each \\(u_i\\) into two nearby nodes \\(u_i\\pm\\varepsilon\\).
On the \\(2d\\) split nodes, represent this discrete measure through
degree \\(2d-1\\) by cardinal interpolation. Each split weight tends
to half the original weight: its cardinal polynomial tends to
\\(1/2\\) at its own original root and to zero at every other
original root, where the numerator has two factors of order
\\(\\varepsilon\\) and the denominator only one. All split weights
are therefore positive for sufficiently small fixed \\(\\varepsilon\\).
Now approximate the nodes and the coefficients of \\(B\\) by rationals.
For degrees \\(0,\\ldots,q\\) use exactly the new rational moments
\\(\\int X^k H\\widehat B^2\\); approximate the higher moments of the
original discrete measure by rationals through degree \\(2d-1\\).
The cardinal weights depend continuously on the distinct nodes
and the moments, so close enough choices give rational nodes \\(x_j\\)
in \\((l,r)\\) and strictly positive rational weights \\(\\lambda_j\\)
with
\\[
       \\int_0^1 X^k H(X)\\widehat B(X)^2\\,dX
           =\\sum_{j=1}^{2d}\\lambda_j x_j^k,\\qquad 0\\le k\\le q .
\\]
The identities are rational and extend by linearity to any ordered
field. A nonzero \\(E\\) of degree at most \\(q\\), nonnegative at these
rational nodes, is positive at one of them because \\(2d>q\\).
Thus \\(\\int EH\\widehat B^2>0\\). The paid degree remains
\\(R=2(n-2t)+2+q\\); no real roots or coefficients are imported into
the tableau's coefficient field.

The reachability sets count only active clocks in \\((0,1)\\).
At a selected clock \\(0<c_i<1\\), take \\(E(X)=D(c_i X)\\).
It meets these finite tests. Thus the paid donor rule with
degree \\(R\\) gives a strictly positive effective tap into the
required interval, exactly as above. The largest parent depth
is \\(2G+1\\), so the order requirement is
\\(m+(q+1)(2G+1)+2R+3\\), as stated. For \\(q=3,G=512,J=3\\),
the witness degree is 1,024, \\(R=2{,}045\\), and the order
budget \\(p\\ge m+8{,}193\\) gives \\(6{,}324{,}256\\) retained
stages. This is a conditional count, not an unconditional
stage lower bound. For concave quadratics the earlier budget
\\(m+10G+6\\) remains better than \\(m+14G-2\\).
The arbitrary-degree extension is a written proof, not Lean checked.

## The minimum degree of a target mask

Collect the individual nonzero taps from retained rows at each
target abscissa. A positive-only label requires \\(D(x)\\ge0\\),
a negative-only label \\(D(x)\\le0\\), and a mixed label \\(D(x)=0\\).
A nonzero tap into a discarded stage forces zero at that label,
even when a retained stage shares it. These are constraints on
individual taps, not on their sums.

Let \\(Z\\) consist of the mandatory zero labels and the
negative-only labels in \\([0,1]\\). Form \\(G\\) from
\\((X-z)^2\\) for \\(z\\in Z\\cap(0,1)\\), \\(X-z\\) for \\(z\\le0\\),
and \\(z-X\\) for \\(z\\ge1\\). It is positive inside the unit interval
except at its roots. For each unforced exterior label let its
adjusted sign be its prescribed sign times \\(\\operatorname{sgn}G(x)\\).
In increasing abscissa order, let \\(v_-\\) count the changes among
the adjusted left signs followed by one positive anchor; let
\\(v_+\\) count the changes from that anchor through the adjusted
right signs. Empty lists contribute zero. Then the minimum degree
of a **nonzero** admissible \\(D\\ge0\\) on \\([0,1]\\) is
\\[
          2|Z\\cap(0,1)|+|Z\\setminus(0,1)|+v_-+v_+ .
\\]

Every interior zero of a nonnegative polynomial has even
multiplicity, so \\(D=GQ\\) and \\(Q\\ge0\\) on \\([0,1]\\),
including the finite roots of \\(G\\) by polynomial continuity.
Apply the earlier alternating interpolation argument to the
adjusted signs and the positive anchor at any interior point:
if \\(\\deg Q<v_-+v_+\\), the highest interpolation coefficient
vanishes even though all its summands have one weak sign.
Then all representative values would vanish, which would
force \\(Q=0\\). Thus allowing additional zeros on a pure label
does not lower the minimum. Conversely put a simple root in
each exterior gap where the adjusted sign changes, treating
the anchor as the endpoint on that side. Choose the overall
sign so \\(Q\\) is positive on \\([0,1]\\). This attains the
minimum and leaves every unforced label nonzero.

For the cheaper **concave degree-two** theorem, put
\\(d_- = |Z\\cap(-\\infty,0]|+v_-\\) and
\\(d_+ = |Z\\cap[1,\\infty)|+v_+\\).
A mask of degree at most two with nonpositive quadratic
coefficient exists exactly when there is no forced interior
zero and both \\(d_-,d_+\\le1\\). In that case the construction
puts at most one root on each side. For necessity, a strictly
concave quadratic nonnegative at \\(0,1\\) has one simple root
on each exterior side or at its endpoint in a real closure,
and is positive inside. A forced root already uses that
side's root; otherwise at most one sign change to or from
the anchor is possible, even with weak signs at a root. The
affine cases follow from the minimum-degree argument.
Thus two forced zeros on the same exterior side, or one
forced interior zero, can give minimum degree two without
qualifying for the cheaper concave budget.

This test concerns the target mask alone. It does not imply
that an output mask has the required positive starting moment.
The minimum-degree formula and the concavity criterion were
checked against an exact enumeration of 16,384 sign and
zero profiles, including both endpoint labels.

## The signs may depend on both abscissae

The proof also works for a polynomial \\(D(x,y)\\) of total degree
at most \\(q\\) in the parent and donor abscissae. Require the
same nonnegative output mask and positive starting moment.
For every retained parent, the effective taps \\(a_{ij}D(c_i,c_j)\\)
must be nonnegative, and zero into any discarded stage. At each
retained parent abscissa \\(x\\in(0,1)\\), require that the one-variable
polynomial \\(D(x,xX)\\) be nonzero and nonnegative on \\([0,1]\\).
There is no positivity requirement on a whole square of pairs of
abscissae.

Write \\(D(x,y)=\\sum_{a,b}d_{ab}x^ay^b\\). The effective advance is
\\[
                  M_D\\coloneqq\\sum_{a,b}d_{ab} C^a A C^b .
\\]
Each term costs at most \\(q+1\\) letters in the paid word
conditions. Thus the nonnegative row
\\(\\mathbf b^{\\mathsf T}\\!W(C)M_D^k\\) has the same order budget
as before. At parent abscissa \\(x>0\\) the donor test uses the
density \\(D(x,xX)\\), within the same degree limit. The positive
quadrature witness makes the interval test strict, and its
effective tap propagates to the next nonnegative row. This gives
the same stage count and the same arbitrary-degree order budget.
If the normalized density is always affine or concave quadratic,
one can use the corresponding cheaper two-root budget. These
general-degree localization is still written. The
[native two-clock advance](../../lean/RKCert/ReviewedNative/TwoClockClockPacking.lean)
pays finite sums by total degree and uses the same supported-matrix
donor and grid argument as the target-only theorem.

For example, \\(D(x,y)=x-y\\) allows negative taps to overshooting
donors. At a positive parent abscissa \\(x\\) the normalized
density is \\(x(1-X)\\), so the affine budget \\(m+8G+3\\) applies.
The same donor abscissa can receive positive taps from one parent
and negative taps from another.
The affine overshoot theorem is checked in Lean 4.34.1 and 4.36.0;
its [typed audit](../../lean/AuditTwoClockPacking.lean) checks the
same conditional count at order budget \\(m+4099\\).

This is a genuine separation from the target-only test. An exact
order-five rational ERK tableau with 216 stages and positive
nonzero output weights has \\(a_{ij}(c_i-c_j)\\ge0\\) and five
distinct interior abscissae with both signs of incoming tap.
A sign-fixed target-only mask must have degree at least ten
(two roots counted with multiplicity at each of the five
interior labels); their squared product attains ten. The
two-abscissa mask is degree one. To reproduce the fixture,
use output abscissae \\((1,3,5,7,9)/10\\) and weights
\\((275/1152,25/288,67/192,25/288,275/1152)\\). Recursively
use normalized interpolatory donor nodes
\\((1,3,5,7)/8,(1,3,5)/6,1/2,0\\) at levels 5 to 2,
sharing only the origin. At parents \\(3/10\\) and \\(7/10\\)
insert normalized weights \\(-10^{-5}\\) and \\(10^{-5}\\),
respectively, at physical abscissae \\((8,9,10,11,12)/20\\);
subtract their four cardinal moment contributions from the
original level-five weights. Exact rational evaluation checks
all 17 tree conditions through order five and an order-six
failure. This checks the scope of the sign hypothesis, not
the asymptotic lower bound.

### A finite test for an affine two-abscissa mask

For a fixed retained set, write \\(D(x,y)=a+ux+vy\\), and let
\\(\\theta=(a,u,v)\\). Each actual tap gives a linear sign condition
on \\(\\langle(1,x,y),\\theta\\rangle\\); a nonzero departing tap
gives equality to zero. At the retained parent abscissae
\\(x\\in(0,1)\\), require
\\[
           D(x,0),D(x,x)\\ge0,\\qquad D(x,x/2)\\ge1 .
\\]
The first two conditions enforce nonnegativity on the whole
normalized donor interval. A nonzero slice has strictly
positive midpoint, so scaling allows the last normalization
simultaneously at all the finitely many parents. In fact these
three conditions need only be checked at the smallest and
largest required parent abscissae, because each expression
is affine in \\(x\\).

For a dual obstruction, let \\(C_0\\) be the cone generated by
the coefficient rows of the weak sign and endpoint inequalities,
plus the span of the equality rows. Each midpoint row \\(r_x\\)
is already in this cone, being the average of its two endpoint
rows. No mask exists exactly when \\(-r_x\\in C_0\\) for at least
one required midpoint: that representation forces its value
to be zero. Conversely, if none is forced to zero, linear
inequality duality supplies a weak-feasible vector positive
at each chosen midpoint separately. Sum those vectors and
rescale to obtain the displayed constraints. The finite
linear implication works over any ordered field by
Fourier–Motzkin elimination. This test is for affine slices
and a fixed retained set, not an assertion that positivity
of higher-degree polynomials can be tested by linear
inequalities at fixed points.

## Output sign variation without any restriction on the signs of A

The output mask also gives a general stage-rank obstruction even
when the entries of \(A\) have arbitrary signs. The following
uses only ordinary rooted order, the chronological rank theorem
and elementary linear algebra over an ordered field.

Let \(F_j\) be the forward pure-defect space through grade \(j\),
as in the
[two-sided word count](../DIRK-LINEAR-WORD-BOUND.md#pairing-the-two-filtrations),
now allowing all rooted tree weight vectors with cost equal to
tree order minus one. Let \(Z\) be the set of stages with \(b_i=0\)
or with an abscissa carrying both signs of nonzero output weight.
Use the optimal mask of degree \(\delta=h+v_G\) above, chosen
nonzero at every pure active label. If \(\delta\le p-1\), put

\[
             j\coloneqq\lfloor(p-1-\delta)/2\rfloor .
\]

Then **every vector of \(F_j\) is supported on \(Z\)**.
Indeed for \(\mathbf v\in F_j\) the rooted sum of two trees
multiplies their Butcher weight vectors entrywise, and
multiplication by \(C\) adds one leaf at the root. Since the
scalar model of \(\mathbf v\) is zero and
\(2j+\delta\le p-1\), the order conditions give

\[
                 \mathbf b^{\mathsf T} W(C)
                             (\mathbf v\odot\mathbf v)=0 .
\]

All diagonal weights \(b_iW(c_i)\) are nonnegative, and strictly
positive outside \(Z\). Thus the asserted support restriction
follows. This argument does not need a positive clock, nor
a nonnegative row of \(A\).

Use the first eligible grades \(d_k\) of the
[chronological rank theorem](../DIRK-LINEAR-WORD-BOUND.md#count-the-same-residual-layers-from-both-ends):
\(d_1=2,d_2=6,d_k=2k^2-k+1\) for ERK, and
\(d_1=3,d_2=10,d_k=2k^2+k\) for DIRK (\(k\ge3\)).
Its forward steps through \(j\) apply to the rooted space, since
these are the same residual and closure identities; the
opposite clock polynomials still separate scalar models.
Summing the steps gives the conditional bound

\[
              |Z|\ge\dim F_j
                    \ge\sum_{k\ge1}(j+1-d_k)_+ .
\]

In particular, if \(\delta/p\to\lambda<1\) as \(p\to\infty\),
then

\[
              \liminf |Z|/p^{3/2}\ge(1-\lambda)^{3/2}/6.
\]

The constant follows from summing \(j-2k^2\) through
\(k\le\sqrt{j/2}\), with \(j/p\to(1-\lambda)/2\).
Thus a nearly sign-uniform output cannot avoid paying for
linearly many in \(p^{3/2}\) exceptional stages, even if
all entries of the stage matrix may be signed.

**Sign changes when every output weight is nonzero.**
Suppose no abscissa carries both signs and no weight is zero.
In that case \(Z\) is empty and \(\delta\) is the number of
sign changes of the weights when distinct abscissae are sorted.
The preceding theorem with just its first nontrivial rank
implies

\[
 \delta\ge p-4\quad(\mathrm{ERK}),\qquad
 \delta\ge p-6\quad(\mathrm{DIRK}).
\]

For strict SDIRK the ERK conclusion \(\delta\ge p-4\) also
holds: the first row has nonzero diagonal \(\gamma\), and its
component of \(2A\mathbf c-\mathbf c^{\odot2}\in F_2\) is
\(\gamma^2\ne0\). These inequalities are trivial when their
right sides are negative. For example a real order-20 ERK
tableau with all nonzero output weights and pure-sign
abscissae must have at least sixteen changes of output sign.
This is an obstruction on the output structure, not a new
unconditional stage-count floor.

A second simple count does not need a sign mask. For
\(2j\le p-1\) let \(E_j\) be the full forward stage space;
it has dimension \(\dim F_j+j+1\) by paid scalar separation.
The bilinear form with matrix \(\operatorname{diag}(\mathbf b)\)
restricted to \(E_j\) equals the integral pairing of scalar
models, hence is positive semidefinite. Restricting to the
coordinates with nonnegative weights is injective on \(E_j\):
a vector in its kernel has strictly negative self-pairing
unless zero. Similarly projection to the nonpositive-weight
coordinates is injective on \(F_j\), since a nonzero vector
supported on strictly positive weights cannot have zero
self-pairing. Therefore, writing \(s_+,s_-,s_0\) for the
counts of positive, negative and zero output weights,

\[
          s_-+s_0\ge\dim F_j,\qquad
          s_++s_0\ge\dim F_j+j+1 .
\]

When all output weights are nonzero these yield approximately
\(p^{3/2}/6\) weights of each sign. For a family approaching
the \(p^{3/2}/3\) stage lower coefficient with \(s_0=o(p^{3/2})\),
the two signs must each occur on asymptotically half the stages.
These are written consequences of the paid rooted-product and
chronological rank lemmas, not new Lean certificates.
