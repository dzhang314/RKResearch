# Common-root causal exits for all-live ERK12 at width eighteen

**Result.** This packet excludes the remaining common-root charts of a
strict real all-live ordinary order-twelve tableau at width eighteen:
the large rank-two head with \(N=9,f_4=4\), including its effective
latent fibre, and the two-literal-pair \(r=3\) head with one or two
common roots of \(D,q\). With the
[coprime and rigidity packet](../erk12-eighteen-rank-two-coprime-exit/README.md),
the [five-head exit](../erk12-eighteen-rank-two-five-head-exit/README.md),
and the [earlier invariant-core exits](../erk12-eighteen-aligned-endpoint-fit/README.md),
this excludes **every all-live** real width-eighteen ERK12 tableau.
It does not exclude all tableaux with zero output weights and does
not change the unrestricted stage lower bound.

Here \(D=L_6'/42\) is the fixed degree-five polynomial, with five
simple roots in \((0,1)\), \(C\) is the actual clock, \(w\) the
head, and \(U\) the genuine clock-invariant core. We use
\[
   F_4=U+wP_{r-2},\quad F_5=U+wP_{r-1},\quad F_6=U+wP_r ,
   \qquad D(c)=e_{18}-e_1+u_f+wq(c).
\]
All literal endpoint reads of \(U,w\) vanish. The forward and ordinary
weighted reverse pure flags agree through grade six, and their literal
origin and terminal are the reflected endpoints. Refer to the
[rank-two packing](../erk12-eighteen-rank-two-fibre-packing/README.md)
and [two-pair geometry](../erk12-eighteen-two-pair-middle-geometry/README.md)
for these hypotheses. Reflection uses the actual reversed \(A^\dagger\),
not an independent choice of an adjoint. Set \(g=\gcd(D,q)\) monic,
\(s=\deg g\in\{1,2\}\), \(D_0=D/g\), and \(q_0=q/g\).
Every common root is a simple root of \(D\); no simplicity
assumption is made about \(q\). A normal exterior clock
is disjoint from all fixed \(D\)-roots and satisfies \(D_0=wq_0\);
both factors there are nonzero by the cited packing. Core or
literal endpoint peers at the same clock remain separate.

## 1. Genuine physical quotient reveals and the nonzero first read

At \(r=3\) the exterior has \(12-2s\) normal singletons and two
physical middle indices at each common clock. At \(r=2,s=1\)
there are eight normal exterior labels and two common *quotient
reads* to account for. In the fully cleared case these are
eight normal singletons and two common single physical reads.
If there is a uniform-head latent triple at another label, it is one
of the eight normal labels; its one quotient read occurs at the
middle of its three physical peers, as in the coprime reveal rule.
If the common fibre is itself the head-effective latent case,
it has four physical peers and two quotient reads as proved below.
The [dormant common-root triple](../erk12-eighteen-rank-two-fibre-exits/README.md#3-the-dormant-latent-common-root-cannot-occur)
is already excluded; it is not identified with the effective one.

Let \(\gamma\in Z(g)\), with physical exterior cohort \(R\). Write
\(u=0\) on an ordinary pair, and otherwise use its genuine localized
core direction \(u\) on the effective four-peer cohort. At a
physical prefix of \(R\), the allowed scalar pairs \((F,V)\)
are those for which the coordinates \(F+w_i V\) can be cleared
by a multiple of the actual \(u\). These form a nested subspace
of \(\mathbb R^2\). Its codimension increases at most one when a
physical peer is added: either a correction is already determined
by an earlier nonzero \(u\) read, or the new read is the first
nonzero \(u\) and can be cleared freely, or all \(u\) reads are
zero and a single linear equation is added. The full local
rank is two modulo \(u\) (the four-peer packing gives rank three
for \(1,w,u\)). Thus there are exactly two chronological reveals.
On the ordinary pair these are both individual physical peers.
On a possible uniform-head triple at a *different* normal clock,
the quotient has only one scalar component modulo its local \(u\);
its reveal is the second physical peer because all three amplitudes
are distinct and nonzero.

The first common reveal is a nonzero row detector \(\lambda\)
supported through that read and killing \(u\). Its equation is
\[
                    (\lambda 1) F+(\lambda w) V=0.
\]
We require two nonvanishing guards, and derive both from actual
grade-five-to-six primitives. Put \(P=D/(X-\gamma)\) and
\(Q=q/(X-\gamma)\). The genuine grade-four pair
\[
                 E=P(c)-wQ(c)-u_{\rm active}
\]
has scalar model \(P\); its physical core reads are cleared
by the genuine active-block indicators. On the common effective
latent case one leaves its local \(u\) as a free correction.
The numeric support of \(E\) is confined to the literal endpoints
and the physical exterior cohort at \(\gamma\): multiply the
uncorrected expression by \(c-\gamma\) at any other exterior
row and use \(D=wq\). At the cohort it reads
\(P(\gamma)-Q(\gamma)w\), with a nonzero uniform scaling factor
times \(D_0(\gamma)-q_0(\gamma)w\).
The true input \(CE\) clears the original physical origin
and does not read the physical terminal as predecessor.
Its genuine grade-six primitive model at \(\gamma\) is
\(J[XP](\gamma)\ne0\), the independently checked
[fixed omitted-root gate](../erk12-eighteen-two-pair-middle-geometry/README.md#1-ingress-and-the-true-grade-four-localized-test).

* If \(\lambda w=0\), then \(\lambda1\ne0\). Before the first
  reveal the restriction of \(CE\) to the cohort is removable
  by a multiple of \(u\), since its quotient constraints are still
  zero. After subtracting that genuine pure, the true input vanishes
  at every predecessor of the reveal. Its strict advance has zero
  read at all rows through the reveal. The detector kills both
  the core and head parts of the advance, forcing
  \(J[XP](\gamma)\lambda1=0\), impossible.
* If \(\lambda E=0\) on the cohort, \(CE\) satisfies the first
  revealed quotient equation. It therefore can be cleared by
  one local pure correction on the entire cohort prefix strictly
  before the second reveal; the nested quotient equation did not
  change before that reveal. The strict advance is zero on that
  prefix and at the reveal, so the now two independent local
  detectors force both scalar and head coefficients of the genuine
  read to vanish. In particular \(J[XP](\gamma)=0\), again impossible.

These arguments make both \(\lambda w\) and
\(D_0(\gamma)\lambda1-q_0(\gamma)\lambda w\) nonzero.
They include an earlier actual peer with \(u_i=0\). They also apply
in reflection, using the anchored right primitive and the reflected
omitted-root gate. At the first reveal only the physical rows then
used are involved; there is no arbitrary high-grade product in
this step.

The forward and reverse reveal lists are precisely reverses of one
another, even in the latent effective four-peer case. Its local
space \(V_{\rm loc}=\operatorname{span}(1,w,u)\) has coordinate
annihilator \(\mathbb R (Bu)\): its dimension is three on four
coordinates, and the paid localized \(bu,bu^2,buw\) are zero.
For a physical prefix \(P\) within this cohort and complement \(S\),
the quotient rank is therefore
\[
 r(P)=|P|-{\bf1}_{\operatorname{supp}u\subset P}
              -{\bf1}_{P\cap\operatorname{supp}u\ne\varnothing}.
\]
Indeed the first subtractand is the dimension of annihilators
supported in \(P\), and the second is the restricted rank of \(u\).
If the support meets both sides each loses one; if all is on
one side that side loses two and the other loses zero. Thus
\(r(P)+r(S)=2\). This proves exact reversal of the two physical
reveal events, not just of projected cardinalities. An ordinary
pair plainly has the same complement property, and the normal
uniform latent triple has its middle peer as reveal in both
directions. All other reveals are literal singleton indices.

## 2. Interpolating the actual paid grades at each cut

Use \(M=4+r-s\). The genuine grade-five pairs are constructed from
\(f(c)+w v(c)\) with \(f(0)=0,\deg f\le5,\deg v\le r-1\).
Their polynomial numerator is
\[
             N=q_0 f+D_0 v,\qquad \deg N\le M .
\]
All such polynomials occur, and the values \(f(\gamma)\) at the
\(s\) common roots are free at fixed \(N\) before imposing
their own chronological tests. Indeed the kernel of this map
is \(f=D_0 p,\ v=-q_0 p,\ p\in XP_{s-1}\), from coprimeness
and the origin anchor \(D_0(0)\ne0\). It has dimension \(s\);
the domain and \(P_M\) have dimensions \(5+r\) and \(5+r-s\).
The kernel can prescribe the \(s\) values of \(f\) at those
distinct nonzero roots by interpolation, since \(D_0\) is
nonzero there.

At all five fixed model roots of \(D\), use the values of \(f\)
as the model vector. A normal exterior label \(x\) requires
\(N(x)=0\) when it has been revealed; its physical read is \(N/q_0\).
Before a common root is begun, \(f(\gamma)\) is free.
Once open (one reveal), the first detector gives exactly
\(f(\gamma)=\tau_\gamma N(\gamma)\) for a finite nonzero
\(\tau_\gamma\), by substituting \(V=(N-q_0 F)/D_0\) in the
preceding detector with both guards. Once both common
reveals have occurred, both \(N(\gamma),f(\gamma)\) vanish.

Thus for a prefix of the revealed slots, let \(H_{\rm cut}\)
be the product of factors \(X-x\) over normal revealed labels
and \(X-\gamma\) over completed common roots. The possible
model vectors \(W\) have this exact description:
\[
\begin{array}{rl}
 N\in H_{\rm cut}P_{M-\deg H_{\rm cut}},&\\
 f(\xi)=N(\xi)/q_0(\xi),&\xi\in Z(D_0),\\
 f(\gamma)=\tau_\gamma N(\gamma),&\gamma\text{ open},\\
 f(\gamma)=0,&\gamma\text{ complete},\\
 f(\gamma)\text{ free},&\gamma\text{ unbegun}.
\end{array}
\]
When writing this room as \(zP_k\) plus free coordinate axes,
\(z\) is zero at completed roots, nonzero on the normal
virtual roots and open common roots, and can be set arbitrarily
at an unbegun root since that coordinate axis is free.
All expressions in this paragraph are on model nodes except the
literal input rules just derived.

For any such model vector, the input pair and the genuine active
mask corrections and local \(u\) corrections clear **all physical
predecessors of the next reveal**. This uses the unchanged
quotient constraint at any intervening unrevealed latent peer,
as in the coprime reveal argument. A normal singleton is zero by
its numerator root; a normal latent triple allows correction of
its one earlier peer before its reveal, and all peers once it is
revealed; common corrections satisfy the chronological allowed
scalar pair. Distinct local corrections have disjoint support.
The origin is anchored and the terminal does not yet contribute.
Therefore the true advance is zero on all physical rows through
the next reveal. Its model is \(Jf\) and its grade-six numerator
is \(N^+=q_0 Jf+D_0 v_+\) with \(\deg v_+\le r\), hence
\(\deg N^+\le M+1\). Its new quotient conditions are the same
ones at the next prefix, now with degree \(M+1\). The identity
on model vectors is thus the inclusion
\[
                         \mathcal J W\subset W^+,
\]
where \(\mathcal J\) is the fixed forward integral of the
degree-five interpolant anchored at zero, and \(W^+\) is
the described post-reveal space with degree allowance \(M+1\).
In every equality of model spaces used below, the two spaces
have the displayed same dimension; invertibility of
\(\mathcal J\) then gives equality. This pays only grades five
and six and does not assume a commutator on the physical tableau.

## 3. Three fixed model tests

Let \(H=\mathcal J^{-1}\) on the five \(D\)-roots. As in the
[coprime rigidity lemma](../erk12-eighteen-rank-two-coprime-exit/README.md#2-a-five-node-invariant-subspace-rigidity-lemma),
\([H,C]=I-u_*\ell\), where \(u_*=X^2D'\) is nonzero at
every model node and \(\ell(v)=[X^4]\operatorname{interp}
(v/X^2)/132\). Use \(K_a=H(C-aI)\).

1. For all-nonzero \(z\), the same rigidity lemma applies
   to invariant \(zP_1\) also when \(a\) itself is one of the
   five model nodes. Its only use of invertibility of \(K_a\)
   was \(A_0\ne0\) once \(K_a z=A_0 z\), and this follows
   here because \((C-aI)z\ne0\) and \(H\) invertible.
   So \(a\in\{0,1\}\) and \(z\) is one of the four monomial
   or three \(X^2D'/(X-1)^d\) profiles of that lemma.
2. If \(z\) is zero at at least one model node and nonzero
   at at least three, there is **no** invariant \(zP_1\)
   for \(K_a\), whether \(a\) is a model node or not.
   The commutator \([K_a,C]z=(C-aI)z-u_*\ell((C-aI)z)\)
   read at a missing node forces \(\ell((C-aI)z)=0\).
   On at least three nonzero nodes the relation with \(Cz\)
   forces \(K_a z=A_0 z\) by degree-two comparison. Again
   \(A_0\ne0\) since \(z\) has more than one nonzero node.
   The zero-read polynomial proof in the rigidity lemma,
   which uses this eigen-equation on all five nodes, makes
   \(z\) a monomial \(X^j\) on all five, impossible.
3. For any one model node \(\gamma\), and any of the seven
   full-support \(P_1\)-rigidity profiles \(z\) up to scale,
   \(H z\) on the other four nodes is **not** in \(zP_1\).
   The exact split-prime table in the companion check tests
   the second divided difference of \(H z/z\) at three
   non-\(\gamma\) nodes. All \(5\cdot7=35\) tests are nonzero
   modulo 181. Every entry of \(\mathcal J\) also is nonzero
   by the same check. For another useful fixed test, if
   \(\delta\ne\gamma\) are model roots then
   \((H e_\delta)_\gamma=\gamma^2D'(\gamma)/
   [\delta^2D'(\delta)(\gamma-\delta)]\ne0\), directly
   from derivative interpolation.

The modular test is degree- and denominator-safe. At 181 the
leading coefficient of \(D\) is a unit and all five roots split
simply, avoid 0 and 1, and have nonzero derivatives. In the number
field splitting \(D\), every root is integral at a place above 181
and the simple reductions are distinct and exhaust the displayed
residues. All actual fractions used in the witness table and the
integral entries have unit denominators there (integration integers
are at most six). Thus any exact identity in the splitting field
would reduce to zero. Multiplying a profile by a nonzero scalar
does not affect its tested ratios. In particular even a real
unknown scalar does not enter this algebraic obstruction.

## 4. Exactly one common root: rank two and rank three

Use total reveal count \(2h\), with \(h=5\) at \(r=2\) and
\(h=6\) at \(r=3\). There are \(2h-2\) normal labels, with
\(M=h\) in both cases. Take the middle input prefix of length \(h\).

If its common root is complete, there are \(h-2\) preceding normal
labels and one completed common factor. Thus \(W=zP_1\) with
the common model node zero and all other four nonzero. The next
reveal is normal, say at \(a\); its output model room is
\(W^+=(C-a)W\) by §2 and the unchanged quotient dimensions.
Hence \(K_a\) preserves \(W\), contradicting test 2.
By reflection the common root also cannot be entirely unbegun
at the middle cut. It must be open there, one reveal in slots
\(1,\ldots,h\) and the other in \(h+1,\ldots,2h\).

If neither of those reveals is in the central two slots \(h,h+1\),
the consecutive cuts \(h-1,h\) both have the root open and take
normal steps. Their spaces are \(zP_2,z'P_1\) with full model
support, \(z'=(C-a)z\) from the first of the two steps. The
rigidity lemma forces the two distinct normal clocks to be 0
and 1 in opposite order. The adjacent comparison in the coprime
packet contradicts this, using the same \(z,z'\) relation.

Otherwise orient the genuine weighted reverse, if necessary, so
the **first** common reveal is at slot \(h\). If the second is
at \(h+1\), the cut \(h\) has full-support \(W=zP_1\);
completion yields \(W^+=(C-\gamma)W\) even at the common node
because its map factor is zero there. So test 1 applies with
\(a=\gamma\in(0,1)\), impossible. If the second reveal is later,
the cut \(h\) is a normal step with full-support \(W=zP_1\),
so \(z\) is one of the seven exact profiles. At the preceding
cut \(h-1\) the common first reveal requires
\[
                  \mathcal J(zP_1+\mathbb R e_\gamma)=zP_2 :
\]
the same \(h-1\) normal factors precede both cuts, before the
reveal \(f(\gamma)\) was free and the numerator quotient
degree was one, and after the reveal the degree allowance
increases by one and the now-open coordinate uses \(\tau_\gamma\).
These rooms both have dimension three. Inverting this equality
would place \(Hz\) in \(zP_1\) off \(\gamma\), contradicting test 3.
This finishes all the one-common-root branches.

## 5. Two common roots: the two-literal-pair chart

Here \(r=3,s=2,M=5\), with eight normal labels, four actual
common reveals, and central input prefix \(m=6\). Let \(t\) be
the number of completed roots there and \(l\) the number
unbegun. If \(t>0,l=0\), the mask has exactly four factors:
there are \(4-t\) normal predecessors and \(t\) completed
common factors. Thus \(W=zP_1\) with a missing model node
and at least three nonzero ones. The next step is either a
normal node or completion of a remaining open common root;
in either case \(W^+=(C-a)W\) and the map on \(W\) is injective
(even if the common-node coordinate is killed, the three
or more remaining normal nodes already separate \(P_1\)).
The dimensions are both two and test 2 is impossible.
Reflection excludes \(t=0,l>0\). The only central states
left with two roots are both open, or one complete and the
other unbegun.

If both are open, the room at \(m=6\) is full-support \(zP_1\).
The next step cannot complete a common root by test 1 and must
be normal. If the preceding step was also normal, both
\(m=5\) and \(m=6\) had two open roots and the consecutive
normal flags of degrees two and one give the coprime adjacent
contradiction. Otherwise the step at slot six was the first
reveal of the second root, say \(\gamma\). The \(m=5\)
room is \(zP_1+\mathbb R e_\gamma\), because the other root
is already open and the same normal factors precede both
cuts. Just as in §4 the \(m=5\) output room is \(zP_2\);
the next normal step makes \(z\) one of the seven profiles,
and test 3 closes this case.

Finally let \(\alpha\) be complete and \(\beta\) unbegun.
There are four preceding normal factors and one completed
factor. The middle room \(W\) consists of a line on the
three normal model nodes, a free \(\beta\) coordinate, and
zero \(\alpha\) coordinate. If the next step were normal
at \(a\), the invariant \(K_a W\subset W\) would contain
\((\beta-a)H e_\beta\), whose \(\alpha\) coordinate is
nonzero by the explicit off-diagonal formula, contradiction.
The next step must therefore be the first \(\beta\) reveal.
The output now is \(W^+=z'P_1\) with \(z'_\alpha=0\), full
support elsewhere, and its restriction on the three normal
nodes is precisely the old line. Both spaces have dimension
two, so \(H(z'P_1)\subset W\). At \(\alpha\) this implies
\(\ell(z')=0\) by the commutator. On the three normal
nodes \(Hz'/z'\) is a constant \(A_0\), and
\(H(Cz')/z'=A_0 X+1\) must also be constant there;
hence \(A_0=0\). Thus \(Hz'\) has support only at \(\beta\).
It is nonzero, so \(z'\) is a nonzero multiple of
\(\mathcal J e_\beta\). This contradicts \(z'_\alpha=0\)
by the fixed nonzero integral entries in test 3.

This finishes the real all-live equality exclusion. The chart
arguments are written and depend on the exact prior real flags.
The accompanying Python and stock Lean verify the finite
scalar split, inverse and divided-difference witnesses, not
the native implication from rooted order.

## 6. All-live coverage ledger and remaining scope

The [no-core obstruction](../erk12-eighteen-no-core/README.md)
gives \(f_5=5,f_6=6\) and a nontrivial invariant core; its
Hermite ingress restricts the head length to \(r=2,3,4\).
The [aligned equality flags](../erk12-eighteen-rank-fifteen-exit/README.md)
and their cited preceding exits give \(bA=bY\), full grade-eight
rank sixteen, and the rank-four true weighted reverse wherever
used. The [endpoint-fit exits](../erk12-eighteen-aligned-endpoint-fit/README.md)
exclude \(r=4\) and all \(r=3\) except the two literal pairs.
The [weighted fibre detector](../erk12-eighteen-weighted-fibre-detector/README.md)
rules out \(r=2,f_4=3\); the remaining rank-two packing gives only
\(N=5,9,10\), exhausted by the five-head, current common-root and
coprime exits respectively. At \(r=3\), the two-pair geometry
has \(\deg\gcd(D,q)\le2\), exhausted by the coprime corollary and
the present one- and two-common-root exits. These are all
branches of the **invertible \(B\)** ingress; singular \(B\) is
not charged against this ledger. In particular this does not
settle the sole-internal ghost chart with \(f_6=7\), or wider
zero-support families.

For standalone scalar replay in this directory run
`python3 replay.py` and `lean Certificate.lean`, with stock
Lean 4.34.1, 4.35.0, 4.36.0 or 4.37.0-rc1. No pinned library or
external package is needed.
