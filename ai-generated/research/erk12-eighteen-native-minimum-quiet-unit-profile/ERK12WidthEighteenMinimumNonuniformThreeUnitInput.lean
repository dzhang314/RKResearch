module
public import ERK12WidthEighteenMinimumQuietUnitQuarticProfile
public import ERK12WidthEighteenMinimumSilentRawCore

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

theorem minimum_silent_raw_pad_mem_core (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (v : Fin 18→K) : scorePad (minimumSilentRawSites A b) v∈U := by
  apply actual_minimum_silent_raw_space_in_core strict ho F Head
  apply mem_score_space.mpr
  intro i hi
  rw [score_pad_at,ite_eq_right hi]

/-- Clear the actual raw coordinates and the first actual unit
peer from the paid degree-five scalar input. The kept living
input still has its exact nominal read off unit. No physical
stage is removed, and the subtracted core representative keeps
the original living amplitude on *every* living row. -/
theorem actual_minimum_nonuniform_three_unit_paid_input
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b)
    {t p : Fin 18} (F : MinimumDelayedVisibleGrowth A b t)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K} (Head : MinimumLiveHead A r U w)
    (inside : U≤zeroSpace A 4) (b0 : b 0≠0)
    {v u : Fin 18→K} (v4 : v∈zeroSpace A 4) (vraw : v∈ghostSpace b)
    (uU : u∈U) (up : u p≠0) (pb : b p≠0) (pc : nodes A p=1)
    (quiet : ∀ i,quadraticSeed A b i*u i=0)
    (P : K[X]) (matching : ∀ i,quadraticSeed A b i*(P.eval (nodes A i)-v i)=0) :
    ∃ x : Fin 18→K,x-evalNodes A (X*P)∈zeroSpace A 5 ∧
      (∀ i,b i=0→x i=0) ∧ x p=0 ∧
      ∀ i,b i≠0→ nodes A i≠1→x i=(nodes A i)*P.eval (nodes A i) := by
  let S := minimumSilentRawSites A b
  let z := evalNodes A (X*P)-diag (nodes A) v
  let u0 := u-scorePad S u
  let a := P.eval 1/u p
  let x := z-scorePad S z-a•u0
  have pad (y : Fin 18→K) : scorePad S y∈U :=
    minimum_silent_raw_pad_mem_core strict ho F Head y
  have u0U : u0∈U := U.sub_mem uU (pad u)
  have paid4 : ∀ y∈U,y∈zeroSpace A 5 := fun y hy=>zeroSpace_mono A (by decide : 4≤5) (inside hy)
  have paid : x-evalNodes A (X*P)∈zeroSpace A 5 := by
    have eq : x-evalNodes A (X*P)= -(diag (nodes A) v)-scorePad S z-a•u0 := by
      funext i
      simp only [x,z,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [eq]
    exact (zeroSpace A 5).sub_mem ((zeroSpace A 5).sub_mem
      ((zeroSpace A 5).neg_mem (diag_zeroSpace A 4 v4)) (paid4 _ (pad z)))
      ((zeroSpace A 5).smul_mem _ (paid4 _ u0U))
  have cleared_u (i : Fin 18) (raw : b i=0) : u0 i=0 := by
    have i0 : i≠0 := fun e=>b0 (e ▸ raw)
    change u i-scorePad S u i=0
    rw [score_pad_at]
    by_cases has : i∈S
    · rw [ite_eq_left has,sub_self]
    · have active : quadraticSeed A b i≠0 :=
        fun zero=>has ((mem_minimumSilentRawSites i).mpr ⟨i0,raw,zero⟩)
      rw [ite_eq_right has,sub_zero]
      exact (mul_eq_zero.mp (quiet i)).resolve_left active
  have liveZ (i : Fin 18) (bi : b i≠0) : z i=nodes A i*P.eval (nodes A i) := by
    have vv := (mul_eq_zero.mp (mem_ghostSpace.mp vraw i)).resolve_left bi
    simp [z,diag_apply,vv]
  have liveX (i : Fin 18) (bi : b i≠0) : x i=z i-a*u i := by
    have no : i∉S := fun found=>bi ((mem_minimumSilentRawSites i).mp found).2.1
    change z i-scorePad S z i-a*(u i-scorePad S u i)=_
    simp only [score_pad_at,ite_eq_right no,sub_zero]
  refine ⟨x,paid,?_,?_,?_⟩
  · intro i raw
    have i0 : i≠0 := fun e=>b0 (e ▸ raw)
    change z i-scorePad S z i-a*u0 i=0
    rw [cleared_u i raw,mul_zero,sub_zero,score_pad_at]
    by_cases has : i∈S
    · rw [ite_eq_left has,sub_self]
    · have active : quadraticSeed A b i≠0 :=
        fun zero=>has ((mem_minimumSilentRawSites i).mpr ⟨i0,raw,zero⟩)
      have e := sub_eq_zero.mp ((mul_eq_zero.mp (matching i)).resolve_left active)
      rw [ite_eq_right has,sub_zero]
      simp [z,diag_apply,e]
  · rw [liveX p pb,liveZ p pb,pc,one_mul,show a*u p=P.eval 1 from div_mul_cancel₀ _ up,sub_self]
  · intro i bi ci
    have u6 := zeroSpace_mono A (by decide : 4≤6) (inside uU)
    rw [liveX i bi,liveZ i bi,F.pure_off_unit u6 bi ci,mul_zero,sub_zero]

#print axioms minimum_silent_raw_pad_mem_core
#print axioms actual_minimum_nonuniform_three_unit_paid_input

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
