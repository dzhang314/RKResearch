# Portable native Lean: physical signed normalization at order thirteen

`RankOneNormalization.lean` proves the [two actual causal surgeries](../dirk13-real-seventeen-terminal-must-miss-one/README.md)
for arbitrary lower-triangular finite matrices, including signed, zero,
repeated and nonmonotone stage data. There is NO assumption of equality
for selected rooted orders in place of `HasOrder`: the source implements
the same recursive binary ordered representation of rooted trees as
`RKCert.Tree` in the main Lean project. Leaf has order one and stage
vector one; attach(c,r) has order |c|+|r| and stage (A φ(c))·φ(r).
`density_nat` identifies the ring-recursive density with the usual
natural tree factorial under the canonical repeated-one embedding.
The standalone stock-Lean presentation avoids a mathlib dependency;
its type names are not a declared import-level alias of RKCert.Tree.

* `true_D1_kills` and `true_D2_kills` derive the full numerical
  annihilators directly from honest denominator-cleared rooted order,
  in any commutative coefficient ring having the indicated half. Insert
  a unary root U(t), respectively add one leaf L(t) at the original
  root. Integration by parts at D1 is exactly W(Ut)−W(t)+W(Lt).
  At D2 it is W(Ut)−W(LUt)−[W(t)−2W(Lt)+W(LLt)]/2. The scalar proof
  cancels the necessary factors using their actual tree identities;
  it does not assume division by every integer in a general ring.
* `stages_preserved` proves that d annihilating all old internal trees
  through size m makes A′=A+w dᵀ identical on all stage vectors through
  size m+1. `weights_preserved` gives all outputs through size m+2
  if b·w=0: at the top, only a unary root's extra input can survive.
  These are direct inductions/cases on complete rooted trees.
* `first13` uses the literal terminal-row correction −e_s D1ᵀ/b_s.
  It establishes Lower, full order 13, all original clocks, D1′=0,
  and equality of every stage vector through size 13.
* `second13_units` displays the two physical pivots in a commutative
  ring. `second13` over a field selects the last nonzero b_r(1−c_r)
  using the actual rooted half moment and proves D2 has no support
  after it. At c_s=1 and D1=0 the literal two-row correction has
  w_r=−1/[b_r(1−c_r)], w_s=1/[b_s(1−c_r)]. Native conclusions:
  Lower, full order 13, unchanged clocks, D1′=D2′=0, and all numerical
  stage vectors through size **12**, not necessarily 13. In particular
  `ac_eq_of_stages` verifies preservation of C(2)'s two physical terms.
* `normalized_surviving_terminal` combines both surgeries and the
  true last-column equation. Its one structural premise `noJoint`
  is precisely that no same-weight lower-triangular order-13
  representative has both signed adjoints zero; the [17-stage strict
  cuts](../dirk13-real-seventeen-c2-essential-adjoint/README.md) prove
  that premise mathematically. Conclusion: for an order-preserving
  first-normalized representative B, t=1−c_s≠0, B_ss=t and
  D2_s=b_s t²/2≠0. No nonzero earlier b_i is required unless a
  second-surgery pivot is actually needed.

The endpoint nonzero b_s is an explicit assumption of the native
theorem, supplied by terminal trimming and the prior s≤16 lower bound.
The proof is not a standalone 18-stage lower theorem: it does not
formalize the independent noJoint cut or the two final chronology
classifications. All seven printed theorems are kernel-checked on
stock Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1, with only the usual
propext, Classical.choice and Quot.sound. Run `lean RankOneNormalization.lean`.
