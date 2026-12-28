module
public import RKCert.ReviewedNative.Chronological.GlobalCauchy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- The retained grades are a disjoint union of whole grade intervals. -/
def keptGrades (S : Finset ℕ) (G : ℕ) : Finset ℕ :=
  S.biUnion (fun u=>Finset.Ico (u*G) (u*G+G))

theorem keptGrades_mem {S : Finset ℕ} {G j : ℕ} :
    j∈keptGrades S G ↔ ∃ u∈S,u*G≤j ∧ j<u*G+G := by
  simp [keptGrades,Finset.mem_biUnion,Finset.mem_Ico]

theorem keptGrades_sum {M : Type*} [AddCommMonoid M]
    (S : Finset ℕ) (G : ℕ) (f : ℕ→M) :
    (∑ j∈keptGrades S G,f j)=∑ u∈S,∑ j∈Finset.range G,f (u*G+j) := by
  have hd : (↑S : Set ℕ).PairwiseDisjoint (fun u=>Finset.Ico (u*G) (u*G+G)) := by
    intro u _ v _ huv
    apply Finset.disjoint_left.mpr
    intro j hu hv
    rw [Finset.mem_Ico] at hu hv
    rcases lt_or_gt_of_ne huv with h|h
    · have h' := Nat.mul_le_mul_right G (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h'
      omega
    · have h' := Nat.mul_le_mul_right G (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at h'
      omega
  rw [keptGrades,Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

theorem keptGrades_subset {S : Finset ℕ} {G q : ℕ}
    (h : ∀ u∈S,u*G+G≤q) : keptGrades S G⊆Finset.range q := by
  intro j hj
  obtain ⟨u,hu,_,hj'⟩ := keptGrades_mem.mp hj
  exact Finset.mem_range.mpr (hj'.trans_le (h u hu))

theorem keptGrades_card_le {S : Finset ℕ} {G q : ℕ}
    (h : ∀ u∈S,u*G+G≤q) : S.card*G≤q := by
  have he : (keptGrades S G).card = S.card*G := by
    simpa [Finset.sum_const, nsmul_eq_mul] using (keptGrades_sum S G (fun _=> (1:ℕ)))
  have hc := Finset.card_le_card (keptGrades_subset h)
  rw [Finset.card_range,he] at hc
  exact hc

/-- Convert a retained natural-grade sum to the corresponding finite-grade sum. -/
theorem sum_fin_grade_filter {M : Type*} [AddCommMonoid M]
    (S : Finset ℕ) (q : ℕ) (hS : S⊆Finset.range q) (f : ℕ→M) :
    (∑ j∈(Finset.univ : Finset (Fin q)).filter (fun j=>j.val∈S),f j.val)=∑ j∈S,f j := by
  apply Finset.sum_nbij Fin.val
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    refine ⟨⟨j,Finset.mem_range.mp (hS hj)⟩,?_,rfl⟩
    simpa using hj
  · intro j _
    rfl

/-- A weight on actual mark atoms, grouped by the grade of the mark. -/
def markGradeSum (D V : ℕ→Submodule K (Fin n→K)) (q : ℕ)
    (f : MarkAtom D V 0 q→F) (j : ℕ) : F :=
  if hj : j<q then
    ∑ k : Sum ↥(birthPositions D (0+j)) ↥(birthPositions V (0+j)),
       f ⟨⟨j,hj⟩,k⟩
  else 0

theorem markGradeSum_nonneg (D V : ℕ→Submodule K (Fin n→K)) (q : ℕ)
    (f : MarkAtom D V 0 q→F) (hf : ∀ i,0≤f i) (j : ℕ) :
    0≤markGradeSum D V q f j := by
  unfold markGradeSum
  split
  · exact Finset.sum_nonneg (fun i _=>hf _)
  · exact le_rfl

theorem markGradeSum_total (D V : ℕ→Submodule K (Fin n→K)) (q : ℕ)
    (f : MarkAtom D V 0 q→F) :
    (∑ j∈Finset.range q,markGradeSum D V q f j)=∑ i,f i := by
  rw [Fintype.sum_sigma]
  rw [← sum_fin_grade_filter (Finset.range q) q (fun _ h=>h)]
  simp only [Finset.mem_range,Fin.isLt,Finset.filter_true]
  apply Finset.sum_congr rfl
  intro j _
  unfold markGradeSum
  rw [dif_pos j.isLt]

/-- Map the birth mark in a local group to its identical global mark. -/
def globalMark (D V : ℕ→Submodule K (Fin n→K)) {g G q : ℕ}
    (h : g+G≤q) (i : MarkAtom D V g G) : MarkAtom D V 0 q :=
  ⟨⟨g+i.1.val,by have := i.1.isLt; omega⟩,match i.2 with
    | .inl k => .inl ⟨k.val,by simpa only [zero_add] using k.property⟩
    | .inr k => .inr ⟨k.val,by simpa only [zero_add] using k.property⟩⟩

theorem globalMark_site (D V : ℕ→Submodule K (Fin n→K)) {g G q : ℕ}
    (h : g+G≤q) (i : MarkAtom D V g G) :
    markAtomSite (globalMark D V h i)=markAtomSite i := by
  rcases i with ⟨j,u|v⟩ <;> rfl

theorem globalMark_sum (D V : ℕ→Submodule K (Fin n→K)) {g G q : ℕ}
    (h : g+G≤q) (f : MarkAtom D V 0 q→F) :
    (∑ i : MarkAtom D V g G,f (globalMark D V h i))=
      ∑ j∈Finset.range G,markGradeSum D V q f (g+j) := by
  rw [Fintype.sum_sigma]
  rw [← sum_fin_grade_filter (Finset.range G) G (fun _ h=>h)]
  simp only [Finset.mem_range,Fin.isLt,Finset.filter_true]
  apply Finset.sum_congr rfl
  intro j _
  unfold markGradeSum
  rw [dif_pos (by have := j.isLt; omega : g+j.val<q)]
  simp only [Fintype.sum_sum_type]
  congr 1
  · apply Fintype.sum_equiv (Equiv.subtypeEquivRight (fun k=>by simp))
    intro k
    rfl
  · apply Fintype.sum_equiv (Equiv.subtypeEquivRight (fun k=>by simp))
    intro k
    rfl

theorem globalMark_mesh (D V : ℕ→Submodule K (Fin n→K)) {g G q : ℕ}
    (h : g+G≤q) (L : Fin q→ℕ) (i : MarkAtom D V g G) :
    markMeshRank D V 0 q L ((markEnum D V 0 q).symm (globalMark D V h i))=
      prefixActive (activePositions (D (g+i.1.val)) (V (g+i.1.val)))
        ((markAtomSite i).val+1)*L ⟨g+i.1.val,by have := i.1.isLt; omega⟩ := by
  simp only [markMeshRank,markStep,markSite,Equiv.apply_symm_apply,globalMark,zero_add]
  rw [← globalMark_site D V h i]
  rfl

/-- Sum every group's weighted marks once and compare with all marks. -/
theorem global_weightedMarks_le {D V : ℕ→Submodule K (Fin n→K)} (hD : Monotone D) (hV : Monotone V)
    (S : Finset ℕ) (h q : ℕ) (s : ↥S→ℕ)
    (Q : ∀ u : ↥S,ScheduledGroup F D V (u.val*scaleGroup h) h (s u))
    (H : ∀ u : ↥S,Fin (Q u).blocks→F)
    (hfit : ∀ u∈S,u*scaleGroup h+scaleGroup h≤q)
    (f : MarkAtom D V 0 q→F) (hf : ∀ i,0≤f i)
    (hle : ∀ (u : ↥S) (i : MarkAtom D V (u.val*scaleGroup h) (scaleGroup h)),
      H u ((Q u).cuts.cell (markAtomSite i))≤f (globalMark D V (hfit u.val u.property) i)) :
    (∑ u : ↥S,(Q u).weightedMarks (H u))≤∑ i,f i := by
  have hg (u : ↥S) : (Q u).weightedMarks (H u)≤
      ∑ j∈Finset.range (scaleGroup h),markGradeSum D V q f (u.val*scaleGroup h+j) := by
    rw [(Q u).weightedMarks_atoms (H u) hD hV,←globalMark_sum D V (hfit u.val u.property)]
    exact Finset.sum_le_sum (fun i _=>hle u i)
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun u _=>hg u)).trans ?_
  rw [Finset.sum_coe_sort S (fun u=>∑ j∈Finset.range (scaleGroup h),markGradeSum D V q f (u*scaleGroup h+j)),←keptGrades_sum S (scaleGroup h),←markGradeSum_total D V q f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (keptGrades_subset hfit) (fun j _ _=>markGradeSum_nonneg D V q f hf j)

end
end RKResearch.Certified.Graded.Chronological
