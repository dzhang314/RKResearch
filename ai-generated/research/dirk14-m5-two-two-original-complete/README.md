# Original real DIRK14 width 19: the M5 cell (k,z)=(2,2) is impossible

**Theorem and scope.** A real ordinary order-14 DIRK
tableau of width 19 cannot simultaneously have full
E11, the original M5 double gain E8→E9, and
(k,z)=(2,2) for the actual reverse and forward
invariant cores. This closes that original rank
cell, not the whole M5 gain, the other double-gain
placements, the whole width-19 problem, or the
unrestricted real stage interval 19–21. There
is no coefficient field transfer here.

## 1. Bind the original hypotheses before splitting

Use the [original full E11 dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
§§1–2, not a projected or modified tableau. The
true C(2) marks, the literal terminal e_s with
c_s=1, A e_s=0 and b_s!=0, and the actual
e7,e8,e9,e10,e11=14,15,17,18,19 give the
original M5, M6, M7^0 bands with dimensions
4,5,6. At (k,z)=(2,2) these are
Ur+q P1, Ur+q P2, Ur+q P3. On the
forward side F6=Uf+w P2, F7=Uf+w P3;
the terminal has e_s=G(c)+u_s+w S(c),
G=xD, deg S<=3. All these are original
tableau relations, irrespective of the
lower forward rank.

The strictly growing forward F3,F4,F5
start at f3=1. Together with the backward
cap F5 ⊂ Uf+w P1 of dimension four, this
gives exactly f5=3 or 4. Only at f5=4
does this cap become equality. At f5=4,
the fourth is either invariant F4=Uf or
escaping F4!=Uf; indeed invariant F4 lies
in the maximal invariant Uf⊂F6 and has
dimension at least two. No escaping argument
is applied to the invariant fourth.

Let Q_r be the actual sum of q_i over every
physical row at numerical clock r. These
are simple numerical pools, not raw q
entries, so vanishing of all Q_r is not
vanishing of q. If these pools are not all
zero, a nonzero scalar rescaling of w or q
does not affect the disjoint split
gamma=0 or gamma!=0 in the actual congruence
bw ∈ gamma q+Ur. For f5=4 the congruence
is proved in
[saturated support](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md)
§1; for f5=3 it is proved afresh in
[unsaturated ingress](../dirk14-m5-two-two-unsaturated-gamma-zero-transfer/README.md)
§1, without claiming w,Cw∈F5.

## 2. Exhaustive exits

* **Every Q_r zero.** The already complete
  [zero-pool theorem](../dirk14-m5-two-two-zero-pool-complete/README.md)
  accounts for both lower forward ranks and
  for escaping/invariant at f5=4. It does not
  need the nonzero-pool congruence defining
  gamma.
* **Some Q_r nonzero, f5=3.** The
  [zero-gamma rank transfer](../dirk14-m5-two-two-unsaturated-gamma-zero-transfer/README.md)
  pays the matched and unmatched actual reverse
  models. The distinct
  [nonzero-gamma rank transfer](../dirk14-m5-two-two-unsaturated-high-gamma-transfer/README.md)
  uses the genuine grade-four v proportional
  to Ah, the scalar/head square at grade eight,
  and the original degree-three reverse cap.
  It pays the fixed two-cut polynomial contacts
  without assuming the saturated fifth or
  E9=D∞. The two exits exhaust f5=3.
* **Some Q_r nonzero, f5=4, gamma=0.** The
  [arbitrary-debit gauge completion](../dirk14-m5-nonzero-pool-gamma-zero-debit-gauge-complete/README.md)
  has exactly these hypotheses and covers both
  invariant and escaping fourth. Its canonical
  reverse chronology does not assume a grid
  location for the discarded debit.
* **Some Q_r nonzero, f5=4, gamma!=0,
  escaping fourth.** The
  [six-and-six exclusion](../dirk14-m5-nonzero-pool-high-head-six-before-exclusion/README.md)
  and its pinned disjoint/distinct-entry and
  timing parents account for all escaping
  fourths. In particular this is not just
  the low-order exclusion for an all-ordinary-
  live local fork, or the lower floor on the
  degenerate reverse positions. The final
  physical split is excluded in both.
* **Some Q_r nonzero, f5=4, gamma!=0,
  invariant fourth.** The
  [exact support theorem](../dirk14-m5-invariant-high-gamma-exact-support/README.md)
  gives 0 as a common root of the actual S and
  squarefree G, so d0=deg gcd(G,S) is 1, 2, or
  3. Degree three is exhausted by the
  [actual overlapping-mask exclusion](../dirk14-m5-nonzero-pool-invariant-cubic-actual-overlap-exclusion/README.md)
  and its pinned disjoint conclusion.
  [The sixth-row theorem](../dirk14-m5-invariant-sixth-row-and-lower-gcd-exclusion/README.md)
  excludes all d0=1 and d0=2 without an
  actual head at a non-G root of S, including
  actual overlap at the shared fixed clock.
  If d0=2 and a non-G root xi of S is an actual
  head, S has the exact factorization
  κ X(X−a)(X−xi), with a a proper root of D
  and G(xi)!=0: the two shared simple roots
  include 0, and the distinct extra real root
  exhausts the degree-three cap. This is
  precisely the [active nongrid exclusion](../dirk14-m5-invariant-high-gamma-active-nongrid-two-fixed-late-exclusion/README.md)
  including its pinned short-chronology parent.
  The guard concerns an **actual head**, not
  whether an unused real root is a raw clock.
  This exhausts the invariant cases.

The split neither assumes a sign of any individual
ordinary coefficient nor replaces the E8→E9
double step by an M4 or M6 rank test. In the
unsaturated nonzero-gamma transfer, terminal-zero
grade-eight pure values do kill the unique scalar
leak: the original E8 strip has P7 scalar part, pure
F8 is orthogonal to P5 by order 14, and the first
physical zero leaves only L6+L7, nonzero at the
literal terminal. A clean unmasked nonterminal
coordinate at numerical 1 is impossible by the
terminal identity; this is separate from allowing
dirty preterminal repeats at that clock.

## 3. Independent status and replay

With the original dispatcher the other small
M5 rank cells keep their previously proved exits;
the outstanding M5 (1,1) local-cubic nonidentity
case has nine head labels, disjoint physical
support and a literal duplicate. It is not closed
by this theorem. M3, M4, and M6 conclusions are
unchanged. In particular do not turn this scoped
closure into a new real lower endpoint.

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay checks the direct input digests and all
entries. The actual rank/physical case join is
the proof above, not a native tableau theorem.
The leaf packets contain their own Python and
module-first Lean arithmetic checks where
appropriate; this dispatcher adds no arithmetic
premise or new compiler requirement.
