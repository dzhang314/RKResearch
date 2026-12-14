# Negative coefficients on few clocks do not remove the width barrier

The [cubic-log width bound](NONNEGATIVE-STAGE-COMPLEXITY.md) survives a bounded number
of abscissae carrying negative Runge–Kutta coefficients. If only the output
weights are signed, the bound applies at order \(p-2e\), where \(e\)
is the number of such abscissae.
The restriction concerns **distinct clocks**, not the number or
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

**Sign changes in the output.** If \(A\ge0\), let \(h\) be the number of
clock labels carrying both positive and negative output weights. Sort
the remaining active labels and let \(v\) count sign changes between
consecutive labels. Square the factors for the mixed labels, and put
one linear factor at the midpoint of each sign change. Choose the
overall sign to match the output signs at all pure-sign labels.
This gives a mask of degree \(2h+v\le2e\), with all pure-sign weights
surviving. If a surviving abscissa is strictly positive, the original bound
holds at order \(p-2h-v\); no positivity of the signed polynomial
integral is needed. For distinct active clocks and \(p\ge2\) a
positive clock exists by \(\mathbf b^\top\mathbf c=1/2\).
In particular a single consecutive block of negative weights at
distinct clocks costs at most two orders, regardless of its length.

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
