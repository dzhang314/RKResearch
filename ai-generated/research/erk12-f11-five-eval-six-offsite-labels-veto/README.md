# Six off-evaluation labels in the five-evaluation F11 attachment

Use the [literal five-evaluation dense-six F11 attachment](../erk12-f11-five-eval-distinct-live-order12-veto)
on any of the four exact real heads at any nonzero common
dilation, with arbitrary old output weights, both actuator columns,
and strict raw block. There are eight raw rows at six distinct
clocks, all disjoint from the five old evaluation sites. The only
multiplicities are **two pairs** or **one triple**.
Allow arbitrary individual and pooled weights in each repeated
group, and allow at most one zero ordinary weight among the
singleton raw rows. Clocks need not be sorted by numerical value.

**Neither chart has ordinary order twelve.** The two-pair
proof gives a literal duplicate and the triple proof gives a
chronology-preserving invariant quotient, possibly without
any equal pair. This is not an unrestricted nineteen-stage lower
bound. Retained old contacts, more repeats, or additional dead
singletons are outside this statement.

## 1. The true six-label moment test

If the physical terminal is output-silent, literal truncation
would give a real eighteen-stage order-twelve tableau, contradicting
the [proved floor](../erk12-eighteen-real-coverage-join/PROOF.md).
We may assume its actual ordinary weight is nonzero.

Write \(x\) for a distinct raw label, \(w_x=\sum_{i:c_i=x}\lambda_i\)
for its projected ordinary weight, \(N\) for the monic degree-six
polynomial of those labels, and \(K_5,\ell_s\) for the old nodal
polynomial and bad-site cardinal at \(s=a,b\) as in the
[one-twin proof](../erk12-f11-five-eval-one-raw-twin-veto).
The established true old rank and original marked conditions
give old support only at the five evaluation sites, exact
scalar quadrature through degree eleven, and the six pure
actuator moments \(\sum_x x^m\alpha_{x,s}=b_s s^m\) for
\(0\le m\le5\), with
\(\alpha_{x,s}=\sum_{i:c_i=x}\lambda_i U_{i,s}\).
Exactly six labels means there is no free pure numerator:
\[
       P_s=(x-s)N'(x)\alpha_{x,s}=-b_s N(s)
\]
is a constant. If a singleton ordinary weight is zero then
both \(P_s=0\), regardless of its individual actuator.

For a covector \(v\) passing the original cost-\(k\) eligible
tests, \(1\le k\le4\), put
\[
    v_x^\#=\sum_{i:c_i=x}v_i,\qquad
    \gamma_{x,s}=\sum_{i:c_i=x}v_i U_{i,s}.
\]
Again the two sums are **separate physical operations**.
The safe and paired tests are
\[
        v E(K_5P_{6-k})=0,\qquad
        v(s^mE\ell_s+C^mU_s)=0\quad(0\le m\le5-k).
                                                               \tag{1}
\]
Here \(C\) multiplies by the primal clock. Thus
\(v_x^\#=p(x)/(K_5(x)N'(x))\) for \(p\in P_{k-2}\), interpreting
a negative degree bound as zero. If \(Z_s\) interpolates
\((x-s)N'(x)\gamma_{x,s}\) on the six labels, the consecutive
difference tests give \(\deg Z_s\le k\), and the genuine
zero mark gives \(Z_s(s)=-p(s)/K_5'(s)\).

Choose a set of \(d\) repeated labels containing every group
where the two actuator columns are **not both known constant
within the group**. It is allowed to include a constant group
as well. Let \(L\) be the product of those nodal factors,
\(Y_s=L Z_s\), and \(G(x)=w_x K_5(x)N'(x)\).
At any singleton, and at any repeated group with both
actuator columns constant there, the literal relations give
\(G(x) Z_s(x)=p(x)P_s\): this does not divide by \(w_x\).
The other groups are zeros of \(L\), so
\[
                  G(x)Y_s(x)=L(x)p(x)P_s
                               \quad\text{for all labels}.      \tag{2}
\]
In particular this keeps any group with \(w_x=0\) and
nontrivial physical products. No surrogate pooled transport
has been asserted.

The exact scalar rule for \(K_5Y_s X^m\), \(m\le6-k-d\),
makes its integral zero: its degree is at most eleven and
the summation numerator \(LpP_s X^m\) has degree at most four
on six labels. Also (2) and cardinal interpolation give
\[
      \int\ell_sY_s=b_sL(s)Z_s(s)
                          -L(s)p(s)P_s/(K_5'(s)N(s))=0 .
\]
Consequently
\[
            Y_s\in P_{k+d},\qquad
            Y_s\perp (K_5/(X-s))P_{7-k-d}.               \tag{3}
\]
If \(pP_s\ne0\) in the cases \(k+d\le4\) used below, then
\(Y_s\ne0\) since \(LpP_s\) has degree at most two and
cannot vanish at all six labels. This again uses no
pooled-mass division.

If \(P_s=0\) and at least \(k+1\) singleton or
actuator-constant labels have \(w_x\ne0\), then \(Z_s=0\):
on such labels \(U_{i,s}=0\) by the pure equation.
It follows from the zero mark that \(p(s)=0\). Whenever
we use this implication, the live-label condition is
checked below. If \(p=0\), the physical singleton components
of \(v\) vanish even at a silent singleton. For \(k\le3\)
the difference equations through degrees zero and one
kill the actual \(\gamma_{x,s}\) separately at the at most
two remaining repeated groups. At \(k=4\) we will only
need this when both actuator columns are constant on
each group, making each \(\gamma_{x,s}=v_x^\# U_{x,s}=0\)
directly. A nonzero anti-pair result makes the original
two actuator entries equal, individually, on that pair.

### Determinant consequences and live-label checks

If \(k+d\le3\), a nonzero \(Y_s\) would force the two
noncommon first determinants at \(s\) to vanish by (3).
If \(k+d=4\) and \(Y_s(1)=0\), a nonzero \(Y_s\) forces
the marked determinant at \(s\). In either case, if
\(P_a=P_b=0\), the earned \(p(a)=p(b)=0\) imply \(p=0\)
for \(k\le3\); at \(k=4\) the physical terminal singleton
at 1 and \(v_{\rm terminal}=0\) give the additional root
\(p(1)=0\). In this cost-four case \(p\) is at most quadratic.
In a marked case with exactly one inactive \(P_t=0\),
use already earned \(p(t)=b_t=0\). Let \(H\in P_5\)
interpolate \(w_x(K_5/(X-t))(x) N'(x)Y_s(x)\).
Then
\((X-t)H-[X^5]H N=LpP_s\)
on all six nodes and as polynomials. Evaluation at \(t\)
gives \([X^5]H=0\); this coefficient is
\(\int (K_5/(X-t))Y_s\) by the true scalar rule and \(b_t=0\).
Adding this to the known \(K_5P_2\) orthogonality pays the
missing marked determinant. Thus the pinned noncommon marked
resultant forces \(p=0\) in all the stated uses.

For \(k\le2\) there are at least three live singleton labels,
enough for an inactive \(P_s\). For \(k=3\) there are at
least four unless there are two pairs and one dead singleton.
In that exception both \(P_s=0\) and only the three genuine
old primitive sites can carry old mass. At least four raw
labels must be live: otherwise at most six sites support
the scalar rule, and in the six-site equality case the
old 0 is necessarily live. A squared nodal test (up to
five sites), or \(X\) times the other five squared factors
at six sites, has positive integral and zero scalar value.
Thus when both pairs have constant actuators at least
one repeated label gives the additional live zero of \(Z_s\).

When only one pair is known constant in this same \(k=3\)
exception, our use is either with a live terminal singleton
at 1, or with the **other** pair at the terminal clock 1.
If the known constant pair had zero pool, there could be
at most four live raw labels. Attaining four forces the
other pair live, so in either chronology there is then
a real live raw mass at 1. With old support \(0,x,y\),
the positivity test with \(1-X\) rules out six or fewer
scalar sites, and seven forces all \(0,x,y\) to be live.
The unique monic polynomial of the other five sites is
the shifted Lobatto one, because it is orthogonal to
\(P_4\) with weight \(X(1-X)\); uniqueness follows from
the positive integral square of the difference.
The exact pinned [contact-ratio check](../erk12-f11-dense-six-tight-suffix-cap/lobatto.py)
excludes those true \(x/y\) on all four branches. Hence the
known constant pair is live, supplying the missing fourth
zero of \(Z_s\). This reasoning requires effective nonzero
mass at 1, not merely a physical occurrence of that clock.

Finally, our \(k=4\) use has all actuators constant within
each repeated group and a live terminal singleton at 1.
If some \(P_s\ne0\), every \(w_x\) is nonzero, since a
zero mass at a constant group or singleton would make
that constant numerator zero. If both \(P_s=0\), the
same Lobatto argument and live singleton 1 force at least five
live raw labels. Either way \(Z_s=0\) for an inactive
column by \(\deg Z_s\le4\). This pays the claimed
inactive-column checks without assuming signs on the weights.

## 2. True word propagation, before quotienting

Call \(v\) of cost \(k\) if \(v f_\tau=0\) for **every**
original tree of sizes \(7\) through \(12-k\), with
\(f_\tau=Eh_\tau+e_\tau\) from the one-twin proof.
This implies (1) at cost \(k\) by the original eligible ranks.
For \(j=0,1\) the true deviations
\(\delta_j=\lambda T^jB-\lambda T^{j+1}/(j+1)\), \(T=1-X\),
have cost \(j+1\) by their marked actual unary equation.
If \(v\) has cost \(k\le3\), the real \(vC\) has cost \(k+1\):
adding one physical leaf at the root gives
\(f_{\tau^+}-C f_\tau\in E(K_5P_1)\), since the degree
is at most six and the old evaluation sites are literal.
That difference is killed by (1).
If \(v_x^\#=\gamma_{x,s}=0\) for each group and both sites,
the actual unary identity
\[
       f_{[\tau]}=B f_\tau+E(h_{[\tau]}-Ih_\tau)
                              +\sum_s U_s(h_{[\tau]}-Ih_\tau)(s)
\]
shows that \(vB\) has cost \(k+1\), with no
interpolation assumption on the incoming rows.
These assertions hold for all the required original sizes,
not just for projected test vectors.

Use the following genuine initial direction \(v\).
If the physical terminal label is not 1 and is repeated,
the terminal entry of \(\delta_0\) is nonzero. Take
\(v=\delta_0\), cost one; \(p=0\) by degree.
If the terminal is a singleton, degree first forces its
clock 1 at \(\delta_0\), and then at \(\delta_1\) the
constant \(p\) is zero at that terminal label.
If the terminal is repeated at 1, take \(v=\delta_1\)
also. With a triple use the cost-two first argument with
\(d=1\); with two pairs use the marked argument with
both repeated factors, including \(X-1\).
In the latter two cases \(v\) is nonzero: the latest
**live** nonunit raw donor has zero \(\lambda TB\) there,
as every later receiver either has ordinary weight zero
or clock 1, whereas its canonical value is nonzero.
Such a donor exists: at most one live raw label would
give at most six scalar sites, equality requiring the old
0 to be live, contrary to the positive nodal tests.
In every use \(v\) is projected zero and the genuine
\(\gamma_{x,s}\) vanish separately. It is initially of
cost one in the terminal nonunit case and cost two in
the terminal unit case.

## 3. Two-pair clause: exact strict duplicate

Each active pair of a nonzero \(v\) has its two actuators
constant by the separate products. If \(v\) activates both
pairs, isolate the pair with the chronologically earlier
**later member** by \(vC\) minus the other clock times \(v\).
Call the resulting nonzero scalar multiple of an anti-pair
\(\eta\). It has cost one greater than \(v\). Both pairs
are constant. If the starting cost was one, \(\eta B\)
passes cost three with \(d=0\), a first determinant
case. If it was two, the physical terminal is a singleton
at 1: a repeated terminal at 1 could not be an active pair
because \(v\) is projected zero and its terminal coefficient
is zero. Then \(\eta B\) has cost four with \(d=0\);
it is strictly zero at the terminal singleton, so all
\(Y_s(1)=0\) and \(p(1)=0\). The paid marked
case applies. In either case \(\eta B\) is anti on any
active pair, but its own later member is strictly
unread by both rows and the other pair ends later.
It therefore vanishes.

If \(v\) activates one pair only, put \(\eta=v\).
Its \(B\) image passes cost two or three. With start cost
one, one fixed group leaves \(d\le1\), a first
determinant case. With a terminal singleton 1 and start
cost two, \(k+d\le4\) and all \(Y_s(1)=0\); use the
first or marked case as appropriate. With a repeated
terminal 1 the terminal pair cannot be the active pair;
include its factor \(X-1\) in \(L\) (just \(d=1\)).
This is the paid marked case at \(k=3\).
Thus \(\eta B\) is always projected zero.
Its own pair's later entry is strictly zero and so
its pair contributes nothing. If nonzero it must activate
the other pair, whose later member must be strictly
earlier than the last row in \(\eta\). In particular it
cannot reach a repeated physical terminal. It makes
that other pair constant by the separate \(\gamma\)
identities. Now \(\beta=\eta B\) has one greater cost;
\(\beta B\) passes cost three (first) or cost four with
singleton terminal 1 (marked) and \(d=0\).
Its earlier pair cannot map to any still earlier pair,
and its own later entry is zero. So \(\beta B=0\).
In all branches a nonzero multiple of one anti-pair has
zero \(B\) image. Its two padded incoming rows are
literally equal: common clock, equal actuators, equal
raw row. Merging the later into the earlier preserves
strict chronology and all elementary weights, contradicting
the real eighteen-stage exclusion.

## 4. Triple clause: chronology-preserving invariant quotient

If the terminal is in the triple at 1, the preceding
cost-two result forces \(v=\delta_1\) supported in the
triple, yet its latest **nonunit** live donor is strictly
outside the triple. This is already a contradiction.
Otherwise \(v\) is a nonzero anti-triple at cost one
(terminal nonunit in the triple) or cost two (singleton 1).
Pull back \(vB\). The cost-two first or cost-three marked
case, with \(d=1\) and terminal singleton 1 in the
latter, makes it anti-triple also, with both actual actuator
products killed. If it is dependent on \(v\), nilpotence
of strict \(B\) implies \(vB=0\), giving an invariant line.
Otherwise \(\operatorname{span}(v,vB)\) is the whole
two-dimensional anti-triple plane. It kills both actuator
columns, which are therefore both constant within the
triple. With \(d=0\), \(vB^2\) passes cost three (first)
or cost four (marked, with terminal singleton 1).
It belongs to the same plane. Thus there is a nonzero
\(B\)-invariant space \(W\) of real row covectors supported
on the triple, killing the constant line and both actual
actuators. It need not be generated by literal duplicate
pairs.

Extend \(W\) by zero on the eleven old rows. Then
\(WA\subset W\) for the full physical matrix: \(WID=0\)
by the common raw clock, \(WBED=0\) by invariance, and
\(WU_s=0\). In particular the actual full \(A\) preserves
\(\ker W\) in stage-vector coordinates. Use elimination
with **rightmost** pivots in \(W\): each discarded
coordinate is expressed by its own same-clock earlier
survivors. With \(P\) restriction and \(J\) those strict
reconstructions, \(\operatorname{im}J=\ker W\),
\(PJ=1\), \(J\mathbf1=\mathbf1\), and \(A'=PAJ\) is
strict. It satisfies \(AJ=JA'\). Give the reduced tableau
ordinary weight \(b^{\mathsf T}J\).

Every physical stage vector through size twelve is in
\(\ker W\): for a root, each primitive of a child of size
at most five is nominal on the raw sites and thus constant
on the triple. There can be at most one child of size at
least six (two would cost at least thirteen).
The latter primitive lies in \(\ker W\) by \(A\)
invariance and induction. Multiplication by the remaining
constant-on-triple factors preserves \(\ker W\).
Coordinate restriction \(P\) itself commutes with every
componentwise product. The original rooted recursion
therefore agrees with the reduced one through size twelve,
and so do all elementary weights. A nonzero \(W\) deleted
at least one stage, contradicting the real eighteen-stage
floor. This proof does not assert product closure when a
root has two large children.

## Replay

Use Python 3, SymPy and python-flint. Set RK_RESEARCH_DIR
for an out-of-tree replay.

    sha256sum -c MANIFEST.sha256
    python3 -B verify.py | cmp - verify.log

The replay pins the already checked determinants and reruns
the exact Lobatto contact-ratio source. It independently
audits the physical paired pools and the finite degree
ledger. Finally it compares all 7,813 untouched original and
reduced rooted weights in a rational strict triple control:
the rows are **not** pairwise equal, the quotient is causal,
and a true size-thirteen two-large-child tree distinguishes
the quotient. This is a mathematical chart exclusion with
arithmetic replays, not a native Lean endpoint.
