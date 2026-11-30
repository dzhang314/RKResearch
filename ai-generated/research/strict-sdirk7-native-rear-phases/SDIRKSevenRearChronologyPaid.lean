module
public import SDIRKSevenRearPaid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Two genuinely paid reflected identities at width eight

The rank-two terminal read uses the true reflected second row itself,
not the possibly zero weighted forward defect. No active-weight or
nonzero-seed premise is needed. -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Module Reverse
open SDIRKSix (coord row_coord)
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

lemma adjoint_at_last (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (p : Fin 8 → K) :
    mat A.transpose p 7=γ*p 7 := by
  rw [transpose_at_coord,mat_coord_last ha hd,map_smul,smul_eq_mul,row_coord]

lemma adjoint_at_penultimate (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (p : Fin 8 → K) :
    mat A.transpose p 6=γ*p 6+A 7 6*p 7 := by
  rw [transpose_at_coord,mat_coord_penultimate ha hd,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,row_coord,row_coord]

abbrev reflectedD₂ (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) :
    Fin 8 → K := reflectedStageRow A b 1

abbrev reflectedD₃ (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) :
    Fin 8 → K := reflectedStageRow A b 2

lemma reflectedD₂_mem (ho : HasOrder 7 A b) : reflectedD₂ A b∈annih (treeSpace A 4) :=
  mem_annih.mpr (fun _ hx => reflectedStageRow_treeSpace ho 4 1 (by decide) hx)

lemma reflectedD₃_apply (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8 → K) (i : Fin 8) :
    reflectedD₃ A b i =
      3*mat A.transpose (fun j => b j*(reflectedClock A j)^2) i -
        b i*(reflectedClock A i)^3 := by
  rw [transpose_at_coord,←row_coord (reflectedD₃ A b) i]
  change row (reflectedStageRow A b 2) (coord i)=_
  rw [reflectedStageRow_pair,show ((2+1:ℕ):K)=3 by norm_num]
  simp only [reflectedProbe,pow_zero,mul_one,row_coord]

lemma reflected_terminal_clocks (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    reflectedClock A 7=γ ∧ reflectedClock A 6=γ+(nodes A 7-nodes A 6) := by
  have h := (terminal_chronology ho ha hd hγ).2.2.1
  constructor
  · change 1-nodes A 7=γ
    rw [h,sub_sub_cancel]
  · change 1-nodes A 6=γ+(nodes A 7-nodes A 6)
    linear_combination -h

lemma reflectedD₂_terminal_reads (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    let δ := nodes A 7-nodes A 6
    reflectedD₂ A b 7=b 7*γ^2 ∧
      reflectedD₂ A b 6=b 6*(γ^2+2*γ*δ-δ^2) := by
  intro δ
  obtain ⟨y7,y6⟩ := reflected_terminal_clocks ho ha hd hγ
  have hl := (terminal_chronology ho ha hd hγ).2.2.2.2
  change reflectedClock A 6=γ+δ at y6
  change b 7*A 7 6=δ*b 6 at hl
  constructor
  · change reflectedStageRow A b 1 7=_
    rw [reflectedStageRow_one_apply,adjoint_at_last ha hd,diag_apply,y7]
    ring
  · change reflectedStageRow A b 1 6=_
    rw [reflectedStageRow_one_apply,adjoint_at_penultimate ha hd,
      diag_apply,diag_apply,y6,y7]
    linear_combination (2*γ)*hl

lemma reflected_clock_annih_three {p : Fin 8 → K} (hp : p∈annih (treeSpace A 4)) :
    diag (reflectedClock A) p∈annih (treeSpace A 3) := by
  let V := annih (treeSpace A 3)
  have e : diag (reflectedClock A) p=p-diag (nodes A) p := by
    funext i
    simp only [reflectedClock,diag_apply,Pi.sub_apply,Pi.one_apply]
    ring
  rw [e]
  exact V.sub_mem (annih_antitone (treeSpace_mono A (by decide : 3≤4)) hp)
    (annih_map_diag (diag_treeSpace A 3) (Submodule.mem_map_of_mem hp))

/-- Literal slots 6 and 7 determine the whole paid grade-three dual
row. The two witnesses have triangular reads and do not use the seed. -/
theorem actual_reflected_last_two_unique (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) {p : Fin 8 → K}
    (hp : p∈annih (treeSpace A 3)) (h7 : p 7=0) (h6 : p 6=0) : p=0 := by
  let V := annih (treeSpace A 3)
  let V₀ := zeroAt V (7:Fin 8)
  let r := reflectedD₂ A b
  let n := mat A.transpose r-γ • r
  obtain ⟨b7,b6,_,cneq,link⟩ := terminal_chronology ho ha hd hγ
  have r7 : r 7=b 7*γ^2 := (reflectedD₂_terminal_reads ho ha hd hγ).1
  have r7n : r 7≠0 := r7 ▸ mul_ne_zero b7 (pow_ne_zero 2 hγ)
  have r4 : r∈annih (treeSpace A 4) := reflectedD₂_mem ho
  have r3 : r∈V := annih_antitone (treeSpace_mono A (by decide : 3≤4)) r4
  have a3 : mat A.transpose r∈V :=
    annih_map_transpose (mat_treeSpace A 3) (Submodule.mem_map_of_mem r4)
  have n7 : n 7=0 := by
    change mat A.transpose r 7-γ*r 7=0
    rw [adjoint_at_last ha hd,sub_self]
  have n6 : n 6≠0 := by
    have an : A 7 6≠0 := by
      intro z
      rw [z,mul_zero] at link
      exact mul_ne_zero (sub_ne_zero.mpr cneq) b6 link.symm
    change mat A.transpose r 6-γ*r 6≠0
    rw [adjoint_at_penultimate ha hd,add_sub_cancel_left]
    exact mul_ne_zero an r7n
  have n0 : n≠0 := fun e => n6 (congrFun e 6)
  have nm : n∈V₀ := mem_zeroAt.mpr ⟨V.sub_mem a3 (V.smul_mem _ r3),n7⟩
  have cut : coordinate (K:=K) (7:Fin 8)∉treeSpace A 3 := by
    intro h
    have e := mem_annih.mp r3 _ h
    rw [row_coordinate] at e
    exact r7n e
  have d3 := finrank_annih (treeSpace A 3)
  rw [(grade_three_rank ho ha (fun i => hd i ▸ hγ)).1,Fintype.card_fin] at d3
  have dr := finrank_zeroAt_annih (treeSpace A 3) (7:Fin 8) cut
  change finrank K V₀+1=finrank K (annih (treeSpace A 3)) at dr
  have d0 : finrank K V₀=1 := by omega
  have span : (K ∙ n)=V₀ := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem n V₀).mpr nm)
    (by rw [finrank_span_singleton n0,d0])
  have p0 : p∈V₀ := mem_zeroAt.mpr ⟨hp,h7⟩
  rw [←span] at p0
  obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp p0
  have h := congrFun hk 6
  change k*n 6=p 6 at h
  rw [h6] at h
  rw [(mul_eq_zero.mp h).resolve_right n6,zero_smul] at hk
  exact hk.symm

/-- The paid seed-clock recurrence holds for the genuine reflected row
even if the original weighted seed vanishes. -/
theorem actual_D₂_clock (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    let r := reflectedD₂ A b
    let δ := nodes A 7-nodes A 6
    γ^2 • (diag (reflectedClock A) r-γ • r) =
      (γ^2+2*γ*δ-δ^2) • (mat A.transpose r-γ • r) := by
  intro r δ
  let V := annih (treeSpace A 3)
  let κ := γ^2+2*γ*δ-δ^2
  have r4 : r∈annih (treeSpace A 4) := reflectedD₂_mem ho
  have r3 : r∈V := annih_antitone (treeSpace_mono A (by decide : 3≤4)) r4
  have a3 : mat A.transpose r∈V :=
    annih_map_transpose (mat_treeSpace A 3) (Submodule.mem_map_of_mem r4)
  have c3 : diag (reflectedClock A) r∈V := reflected_clock_annih_three r4
  obtain ⟨y7,y6⟩ := reflected_terminal_clocks ho ha hd hγ
  change reflectedClock A 6=γ+δ at y6
  obtain ⟨r7,r6⟩ := reflectedD₂_terminal_reads ho ha hd hγ
  change r 7=b 7*γ^2 at r7
  change r 6=b 6*κ at r6
  have link := (terminal_chronology ho ha hd hγ).2.2.2.2
  change b 7*A 7 6=δ*b 6 at link
  apply sub_eq_zero.mp
  apply actual_reflected_last_two_unique ho ha hd hγ
  · exact V.sub_mem
      (V.smul_mem _ (V.sub_mem c3 (V.smul_mem _ r3)))
      (V.smul_mem _ (V.sub_mem a3 (V.smul_mem _ r3)))
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,diag_apply,
      adjoint_at_last ha hd,y7,sub_self,mul_zero]
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,diag_apply,
      adjoint_at_penultimate ha hd,y6,r6,r7]
    linear_combination (-κ*γ^2)*link

/-- The independent paid cubic check on the actual reflected quadratic.
At each terminal coordinate it is detected by the same two literal rows. -/
theorem actual_D₃_mixed (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    reflectedD₃ A b=diag (reflectedClock A) (reflectedD₂ A b) +
      mat A.transpose (reflectedD₂ A b) := by
  let r := reflectedD₂ A b
  let V := annih (treeSpace A 3)
  let δ := nodes A 7-nodes A 6
  have r4 : r∈annih (treeSpace A 4) := reflectedD₂_mem ho
  have a3 : mat A.transpose r∈V :=
    annih_map_transpose (mat_treeSpace A 3) (Submodule.mem_map_of_mem r4)
  have c3 : diag (reflectedClock A) r∈V := reflected_clock_annih_three r4
  have p3 : reflectedD₃ A b∈V := mem_annih.mpr (fun _ hx =>
    reflectedStageRow_treeSpace ho 3 2 (by decide) hx)
  obtain ⟨y7,y6⟩ := reflected_terminal_clocks ho ha hd hγ
  change reflectedClock A 6=γ+δ at y6
  obtain ⟨r7,r6⟩ := reflectedD₂_terminal_reads ho ha hd hγ
  change r 7=b 7*γ^2 at r7
  change r 6=b 6*(γ^2+2*γ*δ-δ^2) at r6
  have link := (terminal_chronology ho ha hd hγ).2.2.2.2
  change b 7*A 7 6=δ*b 6 at link
  change reflectedD₃ A b=diag (reflectedClock A) r+mat A.transpose r
  apply sub_eq_zero.mp
  apply actual_reflected_last_two_unique ho ha hd hγ
  · exact V.sub_mem p3 (V.add_mem c3 a3)
  · change reflectedD₃ A b 7-(reflectedClock A 7*r 7+mat A.transpose r 7)=0
    rw [reflectedD₃_apply,adjoint_at_last ha hd,adjoint_at_last ha hd]
    rw [y7,r7]
    ring
  · change reflectedD₃ A b 6-(reflectedClock A 6*r 6+mat A.transpose r 6)=0
    rw [reflectedD₃_apply,adjoint_at_penultimate ha hd,adjoint_at_penultimate ha hd]
    rw [y6,y7,r6,r7]
    linear_combination (2*γ^2)*link

#print axioms actual_reflected_last_two_unique
#print axioms actual_D₂_clock
#print axioms actual_D₃_mixed

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
