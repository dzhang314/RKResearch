# Clean carriers of every head residue, and a chronological gate for a matched pair

Throughout the actual real late-surplus, one-adjoint-escape, full-spread
nineteen-stage ERK12 chart of head lengths \((2,3)\), suppose the forward
core is two-layer. No choice of the fourth dirty clock, marker root,
or even which stage occurs first at 7 and 8 is required.

1. The Cauchy residue \(M_\xi=gW^\xi\) of the true backward head \(g\)
   and forward head \(W\) receives **zero total contribution from each
   individual forward dirty block**, at every clock \(\xi\).
   Every effective label therefore has a nonterminal clean stage with
   \(g_i W_i\ne0\). In particular **no nonfixed marker root can be
   effective**: no matching clean or dirty stages can change their
   \(W\)-value there. Any genuinely varying matched pair occurs at a
   shared root of the original fixed polynomial \(F\) and affine \(Q\),
   and at that same clock some clean stage contributes nonzero residue.
2. Exactly eleven distinct nonterminal clean labels occur if there is
   no effective shared \(F,Q\)-root, and exactly ten if there is one.
   The literal terminal is not counted as a clean representative in
   this statement, but another stage at numerical clock one may count.
3. Before the later member of any nonterminal equal-\(W\) matched pair,
   **at least four** distinct nonfixed clean clock labels have already
   occurred. At least five are required if there is no effective
   shared root, and six if \(Q\) is constant. In particular no such
   pair can have its later member through stage 10 in either inlet,
   independent of the rank of any particular set of prefix columns.

Here matched means identical numerical clock, \(d\)-value, and \(v\)-value
for the primal \(d,\ v=Ad\). These are original tableau statements, not
an order claim on a reduced grid or a new unrestricted stage bound.

## 1. No dirty contribution to the effective residue

There are disjoint actual support indicators for \(d\) at one clock
and \(v\) at each of four distinct dirty clocks, with a constant
nonzero amplitude on each block. Distinct blocks can occur at the same
numerical clock. The genuine ordinary grade of the forward quadratic
defect \(d\) is two, of \(v\) is three, and of \(W\) is five. The
[actual adjoint ranks](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md)
give \(g\in\operatorname{Ann}E_8\), so
\[
                         g(dW)=g(vW)=0 .
\]
Each product here is componentwise. The first equality and the
nonzero constant \(d\)-amplitude kill the \(gW\) contribution from
the single \(d\)-block. On every \(v\)-block away from a zero of
\(Q\), the actual marker \(F(c)=e_{19}+u_0+WQ(c)\), \(u_0\in U\),
makes \(W\) constant: \(u_0\) is constant on that physical block,
which cannot contain the terminal. Since \(g\) kills the particular
indicator in \(U\), this block's \(gW\) contribution is zero. The
nonzero \(Q\) has degree at most one, and the four \(v\)-blocks
have distinct labels. Thus at most one \(v\)-block is left; the
second displayed equality and that block's nonzero \(v\)-amplitude
kill its contribution too. One may not infer this from a signed
sum over all dirty donors without using the marker and their clock
separation.

The true [Cauchy classification, §3](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
has \(M_\xi\ne0\) on **every** effective label
(\(W^\xi\notin U^\xi\)); the terminal head is zero. The first
conclusion follows. If \(Q(\xi)=0,\ F(\xi)\ne0\), the marker
forbids any nonterminal clean at \(\xi\). So \(M_\xi=0\) and its
head lies in \(U^\xi\); in particular it cannot split a dirty
indicator there. At \(Q(\xi)\ne0\) the marker already forbids
a varying nonterminal matched pair, including a clean pair. This
establishes the claimed restriction without local-singleton assumptions.

Every nonfixed nonterminal clean is effective (its numerical head
is nonzero by the marker). Every fixed root of \(TQ\), where \(T\)
is the genuine backwards coupling, has independent constant by the
same Cauchy theorem; it must have a nonterminal clean because the
constant on a dirty-only fibre belongs to its indicator span.
Conversely a fixed root of \(F\) with \(TQ\ne0\) has the constant in
the indicator space and so cannot have a clean. A fixed effective
label must be a zero of \(Q\), since otherwise the marker puts the
localized head in \(U\). Thus the set of nonterminal clean labels
is exactly the union of the effective labels with the fixed roots
of \(TQ\). If \(m\) is the number of those fixed roots, the two
counts are \(11-m,m\) by the Cauchy census; they overlap precisely
at a possible effective shared root. This proves the second assertion.

## 2. A matched pair which does not change the head

For equal-\(W\) matched indices \(i<j<19\), the difference of
coordinate functionals annihilates every scalar and \(U,W\) at
their common clock. It therefore belongs to the maximal clock-local
invariant part \(K\subset\operatorname{Ann} E_6\). For the claimed
lower bound one need only consider \(j<18\): for a later \(j\) the
same counting follows if the pair has zero physical-18 coordinate,
and otherwise we give the separate physical-18 argument below.
The [two genuine invariant rows](../erk12-nineteen-late-surplus-three-adjoint-inlet/README.md)
span \(K=\langle h,Z\rangle\), \(h_{18}\ne0,\ Z_{18}=0\), with \(Z\)
carried by the reflected double. For \(j<18\) the difference is
therefore proportional to \(Z\). Of the two measured doubled pairs
\((B,g)\), the first and its first exceptional repeat,
\(Z=B-\lambda g\) cannot vanish on both, because those two pairs
are independent. Both belong to the actual physical tableau. The
exceptional repeat is no later in forward index than whichever
of these two rows detects \(Z\), hence has forward index \(\le j\).
Until and including that exceptional doubled repeat in reverse order,
no \(B\)-score lies outside the three reflected labels \(0\), the
half, and its double: this is the [original doubled-clock
calibration](../erk12-nineteen-aligned-fifth-single-clock-resonance/README.md),
also spelled out in the nonneutral inlet. Thus every nonterminal
pooled ordinary label outside these three with nonzero pool must
have a \(B\)-reading at an index **strictly earlier** than \(j\).
Such a reading is clean: \(B\) itself is clean except possibly on
the very double, and has the same clock pools and terminal value
as \(b\).

At least seven nonfixed labels carry nonzero nonterminal ordinary
pool, at least eight without an effective shared root, and at least
nine for a constant marker, by the [clean-carrier moment census](../erk12-nineteen-late-surplus-two-three-clean-carrier/README.md).
Discarding at most three labels gives the stated four, five, or six
distinct earlier nonfixed clean labels. If the later index is 18,
the first seventeen forward stages already contain all but at most
one of these nonterminal clean scores, by the existence of a
clean ordinary carrier with the original pools. This is stronger
than the required inequalities. Finally the [first nine
chronology](../erk12-late-surplus-two-layer-uniform-nine/README.md)
contains only three distinct nonzero clean labels, apart from
the fixed origin. Thus an equal-head match through physical ten
is impossible even in the scalar-rank-degenerate zero-fourth-dirty
case. No property of a sorted or contracted stage ordering was used.
