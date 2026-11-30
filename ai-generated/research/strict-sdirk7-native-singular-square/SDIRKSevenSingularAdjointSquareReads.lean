module
public import SDIRKSevenSingularGhostFrontAdvance
public import SDIRKSevenHiddenActualClone
public import SDIRKSevenTerminalGhostRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.Graded Reverse
open scoped Matrix BigOperators

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

/-- The normalized forward-clock commutator row bR is minus the
positive reflected quadratic defect row. -/
def singularAdjoint (γ : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Fin 8→K) : Fin 8→K :=
  (-(γ⁻¹)^2) • reflectedD₂ A b

theorem singularAdjoint_mem (ho : HasOrder 7 A b) : singularAdjoint γ A b∈annih (treeSpace A 4) :=
  (annih (treeSpace A 4)).smul_mem _ (reflectedD₂_mem ho)

theorem actual_singular_advance_mem (ho : HasOrder 7 A b) (hγ : γ≠0) :
    singularFrontAdvance γ A∈zeroSpace A 3 := by
  have eq : singularFrontAdvance γ A=(γ⁻¹)^3 •
      SDIRKSix.tapMap A γ (SDIRKSix.seed A) := by
    dsimp [singularFrontAdvance]
    rw [SDIRKSix.seed_scaleTable,map_smul,SDIRKSix.tap_scaleTable _ _ _ (inv_mul_cancel₀ hγ),smul_smul]
    rw [show (γ⁻¹)^2*γ⁻¹=(γ⁻¹)^3 by ring]
  rw [eq]
  exact (zeroSpace A 3).smul_mem _ (SDIRKSeven.tap_seed_zero ho)

theorem actual_singular_advance_square (ho : HasOrder 7 A b) (hγ : γ≠0) :
    ∑ i : Fin 8,b i*(singularFrontAdvance γ A i)^2=0 := by
  let g := singularFrontAdvance γ A
  have h := actual_singular_advance_mem ho hγ
  have e := paid_pair_zero ho (by decide : 3+3+1≤7) h (zeroSpace_le_treeSpace _ _ h)
  rw [←e]
  unfold row
  change (∑ i : Fin 8,b i*(g i)^2)= ∑ i : Fin 8,(b i*g i)*g i
  exact Finset.sum_congr rfl (fun i _=>by ring)

/-- The two actual terminal coefficients, with signs in the forward
commutator convention. No division by the penultimate weight. -/
theorem actual_singular_adjoint_terminal (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    singularAdjoint γ A b 6= -arithmeticKappa (rearFirstGap γ A)*b 6 ∧
    singularAdjoint γ A b 7= -b 7 := by
  let v := rearFirstGap γ A
  let δ := nodes A 7-nodes A 6
  have h : δ=γ*v := by
    change δ=γ*(δ/γ)
    field_simp [hγ]
  obtain ⟨r7,r6⟩ := reflectedD₂_terminal_reads ho ha hd hγ
  constructor
  · change -(γ⁻¹)^2*(reflectedD₂ A b 6)= -arithmeticKappa v*b 6
    change reflectedD₂ A b 6=b 6*(γ^2+2*γ*δ-δ^2) at r6
    rw [r6,h]
    unfold arithmeticKappa
    field_simp [hγ] <;> ring
  · change -(γ⁻¹)^2*(reflectedD₂ A b 7)= -b 7
    rw [r7]
    field_simp [hγ]

/-- The actual weighted advance is affine in the clock times the
normalized rear read. This requires only the nonzero rear kappa guard,
proved separately by the finite chart. It is not an assumed profile for
any other grade, and no sign or clock-separation at near rows is used. -/
theorem actual_weighted_singular_advance_affine (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (kr : arithmeticKappa (rearFirstGap γ A)≠0) :
    ∃ a d : K, ∀ i : Fin 8, b i*singularFrontAdvance γ A i=
      singularAdjoint γ A b i*(a+d*clock γ⁻¹ A i) := by
  let V := annih (treeSpace A 3)
  let r := singularAdjoint γ A b
  let x := clock γ⁻¹ A
  let phi := singularFrontAdvance γ A
  let w := diag b phi
  have r4 : r∈annih (treeSpace A 4) := singularAdjoint_mem ho
  have rv : r∈V := annih_antitone (treeSpace_mono A (by decide : 3≤4)) r4
  have xr : diag x r∈V := by
    change diag (clock γ⁻¹ A) r∈V
    rw [clock_scale,SDIRKSix.diag_scale]
    exact V.smul_mem _ (annih_map_diag (diag_treeSpace A 3) (Submodule.mem_map_of_mem r4))
  have wv : w∈V := mem_annih.mpr (fun _ hx=>
    paid_pair_zero ho (by decide : 3+3+1≤7) (actual_singular_advance_mem ho hγ) hx)
  obtain ⟨r6,r7⟩ := actual_singular_adjoint_terminal ho ha hd hγ
  obtain ⟨b7,b6,_,cne,_⟩ := terminal_chronology ho ha hd hγ
  have n6 : r 6≠0 := by
    change singularAdjoint γ A b 6≠0
    rw [r6]
    exact mul_ne_zero (neg_ne_zero.mpr kr) b6
  have n7 : r 7≠0 := by
    change singularAdjoint γ A b 7≠0
    rw [r7]
    exact neg_ne_zero.mpr b7
  have xe (i : Fin 8) : x i=γ⁻¹*nodes A i := congrFun (clock_scale γ⁻¹ A) i
  have hδ : x 7-x 6≠0 := by
    rw [xe,xe,←mul_sub]
    exact mul_ne_zero (inv_ne_zero hγ) (sub_ne_zero.mpr cne)
  let d := (w 7/r 7-w 6/r 6)/(x 7-x 6)
  let a := w 6/r 6-d*x 6
  have sh (i : Fin 8) (j : i=6 ∨ i=7) : a+d*x i=w i/r i := by
    rcases j with rfl|rfl
    · dsimp [a]; ring
    · calc
        _=w 6/r 6+d*(x 7-x 6) := by dsimp [a]; ring
        _=_ := by dsimp [d]; rw [div_mul_cancel₀ _ hδ]; ring
  let q := w-(a • r+d • diag x r)
  have qv : q∈V := V.sub_mem wv (V.add_mem (V.smul_mem _ rv) (V.smul_mem _ xr))
  have qz (i : Fin 8) (j : i=6 ∨ i=7) (n : r i≠0) : q i=0 := by
    change w i-(a*r i+d*(x i*r i))=0
    have e := sh i j
    have h := congrArg (r i*·) e
    rw [mul_comm (r i) (w i/r i),div_mul_cancel₀ _ n] at h
    linear_combination -h
  have zq := actual_reflected_last_two_unique ho ha hd hγ qv (qz 7 (Or.inr rfl) n7)
    (qz 6 (Or.inl rfl) n6)
  refine ⟨a,d,fun i=>?_⟩
  have e := congrFun zq i
  change b i*phi i-(a*r i+d*(x i*r i))=0 at e
  change b i*phi i=r i*(a+d*x i)
  linear_combination e

/-- The origin's actual adjoint coefficient vanishes when the singular
seed is supported there. Repeated clock 1 away from origin is retained
as a separate arithmetic guard, not silently decided by chronology. -/
theorem actual_singular_adjoint_head_zero (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (k : arithmeticKappa (frontFirstGap γ A)=0)
    (clear : ∀ i : Fin 8,i≠0 → clock γ⁻¹ A i≠1) :
    singularAdjoint γ A b 0=0 := by
  let g := seed γ⁻¹ A
  have e : g=coordinate (K:=K) (0:Fin 8) := by
    ext i
    by_cases h : i=0
    · subst i
      have q := (actual_front_local_reads ho ha hd hγ).seed0
      change g 0=1 at q
      simpa [coordinate] using q
    · have q := actual_normalized_cubic_seed_clock ho ha hd hγ i
      change (clock γ⁻¹ A i-1)*g i=g 1*singularFrontAdvance γ A i at q
      have q1 := (actual_front_local_reads ho ha hd hγ).seed1
      change g 1=arithmeticKappa (frontFirstGap γ A) at q1
      rw [q1,k,zero_mul] at q
      have h0 := (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr (clear i h))
      simp [coordinate,h,h0]
  have hg : g∈treeSpace A 4 := by
    change seed γ⁻¹ A∈treeSpace A 4
    rw [seed_scale]
    exact (treeSpace A 4).smul_mem _ (zeroSpace_le_treeSpace _ _
      (zeroSpace_mono A (by decide : 2≤4) (SDIRKSix.seed_zero A)))
  have z := mem_annih.mp (singularAdjoint_mem (γ:=γ) ho) g hg
  rw [e,row_coordinate] at z
  exact z

#print axioms actual_singular_advance_square
#print axioms actual_weighted_singular_advance_affine
#print axioms actual_singular_adjoint_head_zero
end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
