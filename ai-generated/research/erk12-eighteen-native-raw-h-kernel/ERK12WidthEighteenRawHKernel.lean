module
public import ERK12WidthEighteenReverseBand
public import ERK12WidthEighteenGhostIngress
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse RKCert.Endpoint RKCert.Endpoint.WeightedClock RKCert.OneEscape
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

abbrev reflectedHMark (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) (n : ℕ) :=
  (diag (reflectedClock A)^n) (quadraticSeed A b)

theorem reflectedHMark_at (i : Fin 18) (n : ℕ) :
    reflectedHMark A b n i=(reflectedClock A i)^n*quadraticSeed A b i := by
  rw [reflectedHMark,diag,LinearMap.pow_mulLeft]
  rfl

variable [CharZero K]

/-- Four literal dual h marks give an exact test for the numerical
grade-six bank. Every evaluation and pairing is on the original
physical coordinates, including the raw rows. -/
theorem actual_sharp_E6_iff_h_marks (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7) (v : Fin 18→K) :
    v∈treeSpace A 6 ↔ ∀ k : Fin 4, row (reflectedHMark A b k.val) v=0 := by
  obtain ⟨_,whole,_⟩ := actual_sharp_reverse_h_band ha ho f6
  rw [weightedBand_eq_actual_clock_chain] at whole
  let C := diag (reflectedClock A)
  let h := quadraticSeed A b
  constructor
  · intro inE k
    have p : reflectedHMark A b k.val∈annih (treeSpace A 6) := by
      rw [whole]
      exact ((clock_chain_le_iff (T:=C) (U:=⊥) (w:=h) 4).mp le_rfl).2 k.val k.isLt
    exact mem_annih.mp p v inE
  · intro marks
    have sub : annih (treeSpace A 6) ≤ (row v).ker := by
      rw [whole]
      apply (clock_chain_le_iff (T:=C) (U:=⊥) (w:=h) 4).mpr
      refine ⟨bot_le,fun k hk=>?_⟩
      have r := marks ⟨k,hk⟩
      change row v (reflectedHMark A b k)=0
      rw [row_apply,dotProduct_comm,←row_apply]
      exact r
    rw [←annih_annih (treeSpace A 6)]
    apply mem_annih.mpr
    intro w inW
    exact sub inW

omit [CharZero K] in
/-- A raw anchored numerical grade-six column has no scalar model.
The origin is not removed from this assertion. -/
theorem actual_raw_anchored_E6_is_pure (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {v : Fin 18→K} (raw : v∈ghostSpace b) (origin : v 0=0) (paid : v∈treeSpace A 6) :
    v∈zeroSpace A 6 := by
  apply origin_paid_probes_pure ha ho (q:=6) (by decide) (by decide) paid origin
  intro k _
  change (∑ i,(b i*(nodes A i)^k)*v i)=0
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_right_comm,mem_ghostSpace.mp raw i,zero_mul]

/-- Exact raw H₆ kernel in the sharp branch. Raw coordinates alone
are not enough if the original physical origin is among them. -/
theorem actual_sharp_anchored_H6_iff_h_marks (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18→K} (raw : v∈ghostSpace b) :
    v∈zeroSpace A 6 ↔ v 0=0 ∧ ∀ k : Fin 4, row (reflectedHMark A b k.val) v=0 := by
  constructor
  · intro inF
    exact ⟨origin_zeroSpace ha 6 inF,(actual_sharp_E6_iff_h_marks ha ho f6 v).mp
      (zeroSpace_le_treeSpace A 6 inF)⟩
  · rintro ⟨origin,marks⟩
    exact actual_raw_anchored_E6_is_pure ha ho raw origin
      ((actual_sharp_E6_iff_h_marks ha ho f6 v).mpr marks)

theorem actual_sharp_silent_raw_axis (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {i : Fin 18} (notOrigin : i≠0) (raw : b i=0) (silent : quadraticSeed A b i=0) :
    coordinate (K:=K) i∈zeroSpace A 6 := by
  apply (actual_sharp_anchored_H6_iff_h_marks ha ho f6 (axis_in_ghostSpace raw)).mpr
  refine ⟨by simp [coordinate,notOrigin],fun j=>?_⟩
  rw [row_coordinate,reflectedHMark_at,silent,mul_zero]

/-- A raw balanced pair at one literal numerical clock is genuine
grade-six pure. Clearing the balance needs no ratio and is valid when
one or both h coordinates vanish. The original origin remains excluded. -/
theorem actual_sharp_balanced_raw_pair (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {i j : Fin 18} (i0 : i≠0) (j0 : j≠0) (bi : b i=0) (bj : b j=0)
    (same : reflectedClock A i=reflectedClock A j) :
    (quadraticSeed A b j) • coordinate i -
      (quadraticSeed A b i) • coordinate j ∈ zeroSpace A 6 := by
  let h := quadraticSeed A b
  let v := h j • coordinate (K:=K) i-h i • coordinate (K:=K) j
  have raw : v∈ghostSpace b := (ghostSpace b).sub_mem
    ((ghostSpace b).smul_mem _ (axis_in_ghostSpace bi))
    ((ghostSpace b).smul_mem _ (axis_in_ghostSpace bj))
  apply (actual_sharp_anchored_H6_iff_h_marks ha ho f6 raw).mpr
  refine ⟨by simp [v,coordinate,i0,j0],fun k=>?_⟩
  change row (reflectedHMark A b k.val)
    (h j • coordinate i-h i • coordinate j)=0
  rw [map_sub,map_smul,map_smul,row_coordinate,row_coordinate,
    reflectedHMark_at,reflectedHMark_at,same]
  simp only [smul_eq_mul,h]
  ring

/-- The genuine A-advance of any F₆ column is F₇. On that *actual*
advance, five ordinary clock moments and three reflected h moments
are paid. This is the protected-successor pool entrance; it does
not assume invariance, a quotient order, or a living penultimate row. -/
theorem actual_sharp_paid_successor_probes (ha : ∀ i j,i≤j → A i j=0)
    (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    {v : Fin 18→K} (pure : v∈zeroSpace A 6) :
    mat A v∈zeroSpace A 7 ∧
      (∀ k : Fin 5, probe A b k.val (mat A v)=0) ∧
      (∀ k : Fin 3, row (reflectedHMark A b k.val) (mat A v)=0) := by
  have advanced := mat_zeroSpace_charZero A 6 pure
  obtain ⟨bands,_,_⟩ := actual_sharp_reverse_h_band ha ho f6
  refine ⟨advanced,fun k=>?_,fun k=>?_⟩
  · exact probe_zeroSpace (k:=k.val) ho (by have := k.isLt; omega) advanced
  · have read : reflectedHMark A b k.val∈back A b 3 := by
      rw [bands 3 (by decide),weightedBand_eq_actual_clock_chain]
      exact ((clock_chain_le_iff (T:=diag (reflectedClock A)) (U:=⊥)
        (w:=quadraticSeed A b) 3).mp le_rfl).2 k.val k.isLt
    exact mem_annih.mp (back_annih ho 7 3 (by decide) read) _
      (zeroSpace_le_treeSpace A 7 advanced)

#print axioms actual_sharp_E6_iff_h_marks
#print axioms actual_sharp_anchored_H6_iff_h_marks
#print axioms actual_sharp_silent_raw_axis
#print axioms actual_sharp_balanced_raw_pair
#print axioms actual_sharp_paid_successor_probes

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
