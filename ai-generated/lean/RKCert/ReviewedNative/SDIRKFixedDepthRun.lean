module

public import RKCert.ReviewedNative.SDIRKFixedDepthOwnerReceipts

@[expose] public section

/-! # Iterate the fixed-depth paid construction on literal placed roles -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open NewtonTail ParametricNodalMoments PaidClockWeightSchedule
open scoped Matrix

variable {K : Type*} [Field K]

/-- Physical sample-role labels of the entry. -/
def entrySamplePlace (L : ℕ) :
    Fin (2+2*(L+1)) ↪ FixedDepthEntryLabel L :=
  (finSumFinEquiv : Fin 2 ⊕ Fin (2*(L+1)) ≃ Fin (2+2*(L+1))).symm.toEmbedding.trans
    ⟨Sum.inr,fun _ _ eq => Sum.inr.inj eq⟩

/-- Read only the literal right-role sample coordinates of the
physical entry. None of the initial copy clocks is a sample. -/
def FixedDepthEntry.sampleCohort {P L extra : ℕ} (E : FixedDepthEntry K P L extra) :
    PlacedCohort E.A (Fin (2+2*(L+1))) (fixedDepthIndex L+L+2) :=
  E.cohort.restrict (entrySamplePlace L)

theorem FixedDepthEntry.sampleCohort_banks {P L extra : ℕ} (E : FixedDepthEntry K P L extra) :
    NextCohortBanks E.sampleCohort.clock (fixedDepthIndex L) L := by
  let e : Fin 2 ⊕ Fin (2*(L+1)) ≃ Fin (2+2*(L+1)) := finSumFinEquiv
  let basePlace : Fin 2 ↪ Fin (2+2*(L+1)) := Fin.castAddEmb (2*(L+1))
  let deepPlace : Fin (2*(L+1)) ↪ Fin (2+2*(L+1)) := Fin.natAddEmb 2
  have baseRead : E.sampleCohort.clock ∘ basePlace =
      (fun i => E.cohort.clock (Sum.inr (Sum.inl i))) := by
    funext i
    change E.cohort.clock (Sum.inr (e.symm (e (Sum.inl i))))=_
    rw [e.symm_apply_apply]
  have deepRead : E.sampleCohort.clock ∘ deepPlace =
      (fun i => E.cohort.clock (Sum.inr (Sum.inr i))) := by
    funext i
    change E.cohort.clock (Sum.inr (e.symm (e (Sum.inr i))))=_
    rw [e.symm_apply_apply]
  refine ⟨⟨Finset.univ.image basePlace, by simp [Finset.card_image_of_injective _ basePlace.injective], ?_⟩,
    ⟨Finset.univ.image deepPlace, by simp [Finset.card_image_of_injective _ deepPlace.injective], ?_⟩⟩
  · rw [eval_sampleGramGate_image,baseRead]
    exact E.base
  · rw [eval_sampleGramGate_image,deepRead]
    exact E.deep

/-- A real fixed-depth prefix, with the same noncopy assignment
throughout, an audited actual copy history, and actual next donors. -/
structure FixedDepthRunState {P L extra N : ℕ} {E : FixedDepthEntry K P L extra}
    {box : Finset K} (B : FixedDepthNoncopyBook E N box) (m width : ℕ) where
  A : Matrix (Fin width) (Fin width) K
  b : Fin width → K
  lower : A.IsLowerTriangular
  diagonal : ∀ i, A i i=1
  order : HasOrder (2*m+1) A b
  first : fixedDepthIndex L≤m
  placed : PlacedHistory A (fixedDepthIndex L) (m+1) (fixedDepthCopyMarks L) (fun i => i+L+2)
  owners : FixedDepthCopyClockAudit placed N B.clocks
  sampleWidth : ℕ
  sample : PlacedCohort A (Fin sampleWidth) (m+L+2)
  sampleDistinct : Function.Injective sample.clock
  samplePaid : NextCohortBanks sample.clock m L

/-- The real first birth is exactly the existing paid entry, not
a zero-sized or virtual chronological base. -/
noncomputable def FixedDepthEntry.runState {P L extra N : ℕ} (E : FixedDepthEntry K P L extra)
    {box : Finset K} (B : FixedDepthNoncopyBook E N box) (big : 10≤L) (within : 2*N+1≤P) :
    FixedDepthRunState B (fixedDepthIndex L) (fixedDepthBeforeWidth L+extra) :=
  ⟨E.A,E.b,E.lower,E.diagonal,E.order,le_rfl,E.copyHistory big,E.copyClockAudit big within B,
    2+2*(L+1),E.sampleCohort,E.distinct.comp (entrySamplePlace L).injective,E.sampleCohort_banks⟩

/-- One chronological step from an actual state, with both paid
banks taken from the actual most recent sample cohort. -/
theorem FixedDepthRunState.exists_paidSucc {P L extra N m width : ℕ} {E : FixedDepthEntry K P L extra}
    {box : Finset K} {B : FixedDepthNoncopyBook E N box} (S : FixedDepthRunState B m width)
    (big : 10≤L) (bound : m+1≤N) (run : fixedDepthFirstLoan L≤N) (within : 2*N+1≤P)
    (paid : (P.factorial : K)≠0) (wide : 2*N+1+5*(L*L)<box.card) :
    Nonempty (FixedDepthRunState B (m+1) (width+fixedDepthExtra L (m+1))) := by
  let n := m+1
  have afterEntry : fixedDepthIndex L<n := Nat.lt_succ_of_le S.first
  have order : HasOrder (2*n-1) S.A S.b := by
    rw [show 2*n-1=2*m+1 by dsimp [n]; omega]
    exact S.order
  let prior : PlacedCohort S.A (Fin S.sampleWidth) (n+L+1) :=
    ⟨S.sample.clock,⟨S.sample.rows.stage,S.sample.rows.clock_eq,
      fun i t ht => S.sample.rows.pureAt i t (by dsimp [n] at ht; omega)⟩⟩
  have priorBanks : NextCohortBanks prior.clock (n-1) L := by
    rw [show n-1=m from rfl]
    exact S.samplePaid
  obtain ⟨_,lift,⟨owners⟩⟩ := S.owners.exists_paidSucc B big afterEntry bound run within paid wide
    S.lower S.diagonal order prior S.sampleDistinct priorBanks
  let Bnow := B.birth n afterEntry bound
  exact ⟨⟨lift.A',lift.b',lift.lower,lift.diagonal,lift.order,afterEntry.le,lift.copyHistory,owners,
    fixedDepthNoncopySlots L n,⟨Bnow.clock,lift.noncopy⟩,Bnow.distinct,lift.nextBanks⟩⟩

/-- Exact physical width through j steps after the entry. All
folded copies are absent from this count. -/
def fixedDepthRunWidth (L extra : ℕ) : ℕ → ℕ
  | 0 => fixedDepthBeforeWidth L+extra
  | j+1 => fixedDepthRunWidth L extra j+fixedDepthExtra L (fixedDepthIndex L+j+1)

/-- Choose B once, then choose the copy clocks and build the actual
physical tableau in chronological order through the requested birth.
This includes every steady loan after warmup and uses no alternate
fixed-depth or variable-depth tableau construction. The final order
here is at least 2(current birth)+1. -/
theorem FixedDepthEntry.exists_paidRun {P L extra N : ℕ} (E : FixedDepthEntry K P L extra)
    (j : ℕ) (big : 10≤L) (through : fixedDepthIndex L+j≤N) (run : fixedDepthFirstLoan L≤N)
    (within : 2*N+1≤P) (paid : (P.factorial : K)≠0)
    (box : Finset K) (wide : 2*N+1+5*(L*L)<box.card) :
    ∃ B : FixedDepthNoncopyBook E N box,
      Nonempty (FixedDepthRunState B (fixedDepthIndex L+j) (fixedDepthRunWidth L extra j)) := by
  obtain ⟨B⟩ := E.exists_noncopyBook big within paid box wide
  refine ⟨B,?_⟩
  induction j with
  | zero => exact ⟨E.runState B big within⟩
  | succ j previous =>
    obtain ⟨S⟩ := previous (by omega)
    exact S.exists_paidSucc big through run within paid wide

end RKResearch.Certified.SDIRKReusableCohorts
