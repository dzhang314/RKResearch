module

public import RKCert.ReviewedNative.PaidMixedSampleDecoder
public import RKCert.ReviewedNative.NewtonTailFeed
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Paid rows in an actual chronological cohort

A bank is chosen on persistent labels before their scalar values are fixed.
The embedding below records which physical rows already earned those values
and their local rooted grade. In particular, no virtual copy is a donor. -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail MixedMomentSampleDecoder
  ParametricNodalMoments NewtonTail
open scoped Matrix Polynomial

variable {σ ι η K : Type*} [Fintype ι] [Fintype η] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {x : σ → K} {grade : ℕ}

/-- The realized coordinates of one marked cohort. Distinctness and Gram
are only needed on a chosen bank, not on the entire clock family. -/
structure StageCohort (A : Matrix ι ι K) (clock : σ → K) (grade : ℕ) where
  stage : σ ↪ ι
  clock_eq : ∀ i, clocks A (stage i) = clock i
  pureAt : ∀ i, PureAt A (stage i) grade

/-- Later rows cannot change a marked physical donor or its clock. -/
def StageCohort.append (C : StageCohort A x grade)
    (U : Matrix η ι K) (B : Matrix η η K) :
    StageCohort (tableau A U B) x grade := by
  have clk (j : ι) : clocks (tableau A U B) (Sum.inl j) = clocks A j := by
    simpa [clocks, head] using
      congrFun (head_action_of_field A U B (1 : ι ⊕ η → K)) j
  refine ⟨C.stage.trans ⟨Sum.inl, Sum.inl_injective⟩, ?_, ?_⟩
  · intro i
    exact (clk (C.stage i)).trans (C.clock_eq i)
  · intro i t ht
    change normalized (tableau A U B) t (Sum.inl (C.stage i)) =
      (clocks (tableau A U B) (Sum.inl (C.stage i))) ^ ((t.order : ℕ) - 1)
    rw [clk]
    exact (congrFun (head_normalized_of_field A U B t) (C.stage i)).trans (C.pureAt i t ht)

/-- A real decoded append earns a fresh cohort one grade above its
decoder's rooted input cap. This is a purity conclusion about the
tableau, not a prescribed clock profile alone. Take B = γ • 1 for a
simultaneous batch of fresh receivers. -/
def StageCohort.of_paidDecodedAppend {q : ℕ}
    {D : Matrix (Fin (q+1)) ι K} (decode : IsDecoder A q D)
    (B : Matrix η η K) (c : η → K)
    (paid : ∀ m, 0<m → m≤q+1 → (m : K) ≠ 0) :
    StageCohort (tableau A (decodedBaseFeed c B D) B) c (q+2) := by
  let U := decodedBaseFeed c B D
  have feed := decodedBaseFeed_hits_column decode B c
  have clk : tail (clocks (tableau A U B)) = c := by
    unfold clocks
    rw [tail_action_of_field]
    have leafRead := feed leaf (by change 1≤q+1; omega)
    simpa [U, head, tail, normalized_leaf, order] using leafRead
  refine ⟨⟨Sum.inr, Sum.inr_injective⟩, congrFun clk, ?_⟩
  intro i t ht
  change tail (normalized (tableau A U B) t) i =
    (tail (clocks (tableau A U B)) i)^((t.order : ℕ)-1)
  rw [clk]
  exact congrFun (low_pure_of_paid_casts paid feed t ht ht) i

section Bank

variable [DecidableEq σ]

omit [Fintype η] in
private theorem StageCohort.bankReceipts
    (C : StageCohort A x grade) (S : Finset σ) {d r : ℕ} (localSize : d ≤ grade)
    (distinct : Set.InjOn x (S : Set σ))
    (gate : MvPolynomial.eval x (sampleGramGate S r) ≠ 0) :
    (∀ i : S, PureAt A (C.stage i) d) ∧
    Function.Injective (clocks A ∘ (fun i : S => C.stage i)) ∧
    IsUnit (sampleGram (Finset.univ : Finset S) (clocks A ∘ (fun i : S => C.stage i)) r).det := by
  have nodal : Lagrange.nodal (Finset.univ : Finset S) (clocks A ∘ (fun i : S => C.stage i)) =
      Lagrange.nodal S x := by
    simp only [Lagrange.nodal_eq, Function.comp_apply, C.clock_eq]
    exact Finset.prod_coe_sort S (fun i => (Polynomial.X : K[X]) - Polynomial.C (x i))
  refine ⟨fun i t ht => C.pureAt i t (ht.trans localSize), ?_, ?_⟩
  · intro i j eq
    apply Subtype.ext
    apply distinct i.property j.property
    simpa only [Function.comp_apply, C.clock_eq] using eq
  · rw [show sampleGram (Finset.univ : Finset S)
        (clocks A ∘ (fun i : S => C.stage i)) r = sampleGram S x r by
        unfold sampleGram
        rw [nodal]]
    exact sampleGram_unit_at_gate S x r gate

omit [Fintype ι] [Fintype η] [DecidableEq σ] in
private theorem moving_bank_ranges {n k : ℕ} (kn : k < n) {S : Finset σ}
    (count : S.card = 2*k) :
    (∀ j : Fin (n-k-1+1), n+k-1+1+j.val ≤ 2*n-1) ∧
    n+k-1+1 ≤ (n-k-1+1)+Fintype.card S ∧
    S.card+2*(n-k-1)+1 ≤ 2*n-1 := by
  rw [Fintype.card_coe, count]
  refine ⟨?_, by omega, by omega⟩
  intro j
  have := j.isLt
  omega

omit [Fintype ι] [Fintype η] in
/-- A scheduled bank of exactly 2*k labels has a nonzero symbolic gate
using no denominator beyond the old order 2*n-1. -/
theorem paid_movingCohort_gate_ne_zero {n k : ℕ} (kn : k < n) (S : Finset σ)
    (count : S.card = 2*k) (paid : ((2*n-1).factorial : K) ≠ 0) :
    (sampleGramGate S (n-k-1) : MvPolynomial σ K) ≠ 0 :=
  sampleGramGate_ne_zero S _ (moving_bank_ranges kn count).2.2 paid

omit [Fintype η] in
/-- Borrow from the previous physical cohort. At birth it earned grade
n+L_old+1; thus both k=1 and k=L_old+1 are allowed whenever
the bank count and scalar gate for that take have been paid. -/
theorem StageCohort.exists_paidBorrowedDecoder [DecidableEq ι] {n k : ℕ}
    (C : StageCohort A x grade) (kn : k < n) (localSize : n+k ≤ grade)
    (hold : HasOrder (2*n-1) A b) (paid : ((2*n-1).factorial : K) ≠ 0)
    (S : Finset σ) (count : S.card = 2*k) (distinct : Set.InjOn x (S : Set σ))
    (gate : MvPolynomial.eval x (sampleGramGate S (n-k-1)) ≠ 0) :
    ∃ D : Matrix (Fin (n+k-1+1)) ι K, IsDecoder A (n+k-1) D := by
  have ⟨moments,size,_⟩ := moving_bank_ranges kn count
  obtain ⟨pure,sites,unit⟩ := C.bankReceipts S (d:=n+k-1+1) (by omega) distinct gate
  exact exists_paid_decoder_of_sampleGram hold paid moments
    (fun i : S => C.stage i) pure sites size unit

/-- After a depth increase, a genuine prepared cohort in the old-plus-head
prefix can pay the next decoder. The true weighted observations still
come only from the old order; the decoder is zero on every unselected
head coordinate. -/
theorem StageCohort.exists_paidPreparedDecoder [DecidableEq (ι ⊕ η)]
    {n k : ℕ} {U : Matrix η ι K} {B : Matrix η η K}
    (C : StageCohort (tableau A U B) x grade) (kn : k < n) (localSize : n+k ≤ grade)
    (hold : HasOrder (2*n-1) A b) (paid : ((2*n-1).factorial : K) ≠ 0)
    (S : Finset σ) (count : S.card = 2*k) (distinct : Set.InjOn x (S : Set σ))
    (gate : MvPolynomial.eval x (sampleGramGate S (n-k-1)) ≠ 0) :
    ∃ D : Matrix (Fin (n+k-1+1)) (ι ⊕ η) K, IsDecoder (tableau A U B) (n+k-1) D ∧
      ∀ j : η, (∀ i ∈ S, C.stage i ≠ Sum.inr j) → ∀ e, D e (Sum.inr j) = 0 := by
  have ⟨moments,size,_⟩ := moving_bank_ranges kn count
  obtain ⟨pure,sites,unit⟩ := C.bankReceipts S (d:=n+k-1+1) (by omega) distinct gate
  obtain ⟨D,decoder,zero⟩ := exists_paid_prefix_decoder_of_sampleGram hold paid moments
    (fun i : S => C.stage i) pure sites size unit
  exact ⟨D,decoder,fun j missing e => zero j (fun i => missing i i.property) e⟩

/-- The actual depth-increase preparation: the old physical bank builds
a decoder, that decoder constructs the fresh simultaneous receivers, and
only their selected actual coordinates enter the deeper decoder. Their
common diagonal is literal; no purity of the preparation is assumed. -/
theorem StageCohort.exists_paidJumpPreparation [DecidableEq ι] [DecidableEq η]
    {n k : ℕ} (C : StageCohort A x grade) (nextSmall : k+1 < n) (localSize : n+k ≤ grade)
    (hold : HasOrder (2*n-1) A b) (paid : ((2*n-1).factorial : K) ≠ 0)
    (S : Finset σ) (count : S.card = 2*k) (distinct : Set.InjOn x (S : Set σ))
    (gate : MvPolynomial.eval x (sampleGramGate S (n-k-1)) ≠ 0)
    (γ : K) (y : η → K) (T : Finset η) (freshCount : T.card = 2*(k+1))
    (freshDistinct : Set.InjOn y (T : Set η))
    (freshGate : MvPolynomial.eval y (sampleGramGate T (n-(k+1)-1)) ≠ 0) :
    ∃ (U : Matrix η ι K),
      let B : Matrix η η K := γ • 1
      (∀ i : η, clocks (tableau A U B) (Sum.inr i) = y i ∧
        PureAt (tableau A U B) (Sum.inr i) (n+k+1)) ∧
      ∃ E : Matrix (Fin (n+(k+1)-1+1)) (ι ⊕ η) K,
        IsDecoder (tableau A U B) (n+(k+1)-1) E ∧
        ∀ j ∉ T, ∀ e, E e (Sum.inr j) = 0 := by
  obtain ⟨D,decode⟩ := C.exists_paidBorrowedDecoder (show k<n by omega) localSize
    hold paid S count distinct gate
  let B : Matrix η η K := γ • 1
  let U := decodedBaseFeed y B D
  let fresh := StageCohort.of_paidDecodedAppend decode B y
    (fun _ pos bound => natCast_ne_zero_of_paid_factorial paid pos (by omega))
  have localFresh : n+(k+1) ≤ (n+k-1)+2 := by omega
  obtain ⟨E,deep,zero⟩ := fresh.exists_paidPreparedDecoder nextSmall localFresh
    hold paid T freshCount freshDistinct freshGate
  refine ⟨U,fun i => ⟨fresh.clock_eq i,fun t h => fresh.pureAt i t (by omega)⟩,E,deep,?_⟩
  intro j hj e
  apply zero j _ e
  intro i hi eq
  change Sum.inr i = Sum.inr j at eq
  exact hj (Sum.inr.inj eq ▸ hi)

end Bank
end RKResearch.Certified.SDIRKReusableCohorts
