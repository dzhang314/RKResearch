module
public import SDIRKSevenExactCrossContacts
public import SDIRKSevenActualTwoEndedPhases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- Exact reduction of the two bank polynomials on the first-neighbor
seed-zero quadratic; it does not posit either orientation of roots. -/
theorem arithmeticCoeffs_of_kappa_zero (u : K) (h : arithmeticKappa u=0) :
    arithmeticCoeffs u = ![3*u+1,1-2*u,u-2] := by
  unfold arithmeticKappa at h
  funext i
  fin_cases i
  · change u^2*(u-1)=3*u+1
    linear_combination (-u-1)*h
  · change -u*(u-2)*(2*u-1)=1-2*u
    linear_combination (2*u-1)*h
  · change (u-2)*(u-1)^2/2=u-2
    linear_combination (-((u-2)/2))*h

theorem aa_Q_at_two_of_kappa_zero (u v : K)
    (hu : arithmeticKappa u=0) (hv : arithmeticKappa v=0) :
    315*causalQ 2 (arithmeticCoeffs u) (arithmeticCoeffs v)=
      -(481*u*v+613*(u+v)+391) := by
  rw [arithmeticCoeffs_of_kappa_zero u hu,arithmeticCoeffs_of_kappa_zero v hv]
  norm_num [causalQ,causalAdvance,betaCross,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

/-- This entire contact exclusion is elementary characteristic-zero
arithmetic. Even the P contact and all finite compiler leaves are
unneeded, including when the two stride roots coincide. -/
theorem no_AA_Q_at_two_of_kappa_zero (u v : K)
    (hu : arithmeticKappa u=0) (hv : arithmeticKappa v=0)
    (q : causalQ 2 (arithmeticCoeffs u) (arithmeticCoeffs v)=0) : False := by
  have e := aa_Q_at_two_of_kappa_zero u v hu hv
  rw [q,mul_zero] at e
  have num : 481*u*v+613*(u+v)+391=0 := by linear_combination e
  unfold arithmeticKappa at hu hv
  have roots : (u-v)*(u+v-2)=0 := by linear_combination hv-hu
  rcases mul_eq_zero.mp roots with eq|sm
  · have eqv := sub_eq_zero.mp eq
    subst v
    have read : (547:K)*u+218=0 := by
      linear_combination (1/4:K)*num+(481/4:K)*hu
    have ue : u=-(218:K)/547 := (eq_div_iff (by norm_num)).mpr (by linear_combination read)
    rw [ue] at hu
    norm_num at hu
  · have prod : u*v+1=0 := by linear_combination u*sm+hu
    have bad : (1136:K)=0 := by linear_combination num-481*prod-613*sm
    norm_num at bad

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

omit [CharZero K] in
/-- A live physical origin always gives visibility. This does not
require ordinary order or any other nonzero weight. -/
theorem actual_visible_of_first_weight (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (b0 : b 0≠0) :
    weightedSeed A b≠0 := by
  intro e
  have f := congrFun e 0
  change b 0*SDIRKSix.seed A 0=0 at f
  rw [SDIRKSeven.seed₀ ha hd] at f
  exact mul_ne_zero b0 (pow_ne_zero 2 hγ) f

omit [CharZero K] in
private theorem raw_front_second_seed (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) :
    SDIRKSix.seed A 1=γ^2*arithmeticKappa (frontFirstGap γ A) := by
  rw [SDIRKSeven.seed₁ ha hd,(actual_front_local_reads ho ha hd hγ).firstTap]
  unfold arithmeticKappa
  ring

omit [CharZero K] in
private theorem raw_rear_kappa (hγ : γ≠0) :
    γ^2+2*γ*(nodes A 7-nodes A 6)-(nodes A 7-nodes A 6)^2 =
      γ^2*arithmeticKappa (rearFirstGap γ A) := by
  unfold rearFirstGap arithmeticKappa
  field_simp [hγ]

omit [CharZero K] in
/-- Zero front neighboring seed pins every nonzero original seed to
the first physical clock. There is no weight assumption. -/
theorem actual_front_support_of_kappa_zero (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hz : arithmeticKappa (frontFirstGap γ A)=0) (i : Fin 8) :
    (nodes A i-γ)*SDIRKSix.seed A i=0 := by
  let g := SDIRKSix.seed A
  have z1 : g 1=0 := by
    change SDIRKSix.seed A 1=0
    rw [raw_front_second_seed ho ha hd hγ,hz,mul_zero]
  have law : γ^2 • (diag (nodes A) g-γ • g) =
      g 1 • SDIRKSix.tapMap A γ g := SDIRKSeven.cubic_seed_clock ho ha hd hγ
  rw [z1,zero_smul] at law
  have e : γ^2*(nodes A i*g i-γ*g i)=0 := congrFun law i
  have v := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hγ)
  linear_combination v

omit [CharZero K] in
/-- The independent raw adjoint law pins a zero-Kappa rear row without
dividing by any weight or assuming reversed order. -/
theorem actual_rear_support_of_kappa_zero (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hz : arithmeticKappa (rearFirstGap γ A)=0) (i : Fin 8) :
    (reflectedClock A i-γ)*reflectedD₂ A b i=0 := by
  let r := reflectedD₂ A b
  have law : γ^2 • (diag (reflectedClock A) r-γ • r) =
      (γ^2+2*γ*(nodes A 7-nodes A 6)-(nodes A 7-nodes A 6)^2) •
        (mat A.transpose r-γ • r) := actual_D₂_clock ho ha hd hγ
  rw [raw_rear_kappa (A:=A) hγ,hz,mul_zero,zero_smul] at law
  have e : γ^2*(reflectedClock A i*r i-γ*r i)=0 := congrFun law i
  have v := (mul_eq_zero.mp e).resolve_left (pow_ne_zero 2 hγ)
  linear_combination v

omit [CharZero K] in
private theorem weighted_D₂_read (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (i : Fin 8) :
    b i*SDIRKSix.seed A i=(SDIRKSix.seed A 7/γ^2)*reflectedD₂ A b i :=
  congrFun (actual_reflected_weighted_seed ho ha hd hγ) i

/-- In a visible chart, a front zero Kappa forces horizon 2 and
rear zero Kappa, even before setting either literal near tap. Only
the already paid two terminal weights are used. -/
theorem actual_kappa_zero_front_forces_rear (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (kf : arithmeticKappa (frontFirstGap γ A)=0) :
    γ⁻¹=2 ∧ arithmeticKappa (rearFirstGap γ A)=0 := by
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  obtain ⟨_,b6,x7,xneq,_⟩ := terminal_chronology ho ha hd hγ
  have c7 : nodes A 7=γ := sub_eq_zero.mp
    ((mul_eq_zero.mp (actual_front_support_of_kappa_zero ho ha hd hγ kf 7)).resolve_right g7)
  have tw : γ*2=1 := by linear_combination x7-c7
  have z : γ⁻¹=2 := by
    calc
      γ⁻¹=γ⁻¹*1 := by rw [mul_one]
      _=γ⁻¹*(γ*2) := by rw [tw]
      _=2 := by rw [←mul_assoc,inv_mul_cancel₀ hγ,one_mul]
  have opp : nodes A 6-γ≠0 := by
    intro q
    exact xneq (c7.trans (sub_eq_zero.mp q).symm)
  have g6 := (mul_eq_zero.mp (actual_front_support_of_kappa_zero ho ha hd hγ kf 6)).resolve_left opp
  have w6 := weighted_D₂_read ho ha hd hγ 6
  rw [g6,mul_zero] at w6
  have r6 : reflectedD₂ A b 6=0 :=
    (mul_eq_zero.mp w6.symm).resolve_left (div_ne_zero g7 (pow_ne_zero 2 hγ))
  have c6 := (reflectedD₂_terminal_reads ho ha hd hγ).2
  rw [r6,raw_rear_kappa (A:=A) hγ] at c6
  exact ⟨z,(mul_eq_zero.mp ((mul_eq_zero.mp c6.symm).resolve_left b6)).resolve_left
    (pow_ne_zero 2 hγ)⟩

/-- The reverse implication needs only the two old head weights and
not ordinary order of a reversed method. The raw D2 law is used
at actual indices 0 and 1, not on formal reflected nodes. -/
theorem actual_kappa_zero_rear_forces_front (ho : HasOrder 7 A b)
    (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b0 : b 0≠0) (b1 : b 1≠0) (kr : arithmeticKappa (rearFirstGap γ A)=0) :
    arithmeticKappa (frontFirstGap γ A)=0 := by
  have r0 : reflectedD₂ A b 0≠0 := by
    intro h
    have w := weighted_D₂_read ho ha hd hγ 0
    rw [h,mul_zero,SDIRKSeven.seed₀ ha hd] at w
    exact mul_ne_zero b0 (pow_ne_zero 2 hγ) w
  have c0 : reflectedClock A 0=γ := sub_eq_zero.mp
    ((mul_eq_zero.mp (actual_rear_support_of_kappa_zero ho ha hd hγ kr 0)).resolve_right r0)
  have dn : nodes A 1-nodes A 0=γ*frontFirstGap γ A := by
    rw [SDIRKSeven.clock₀ ha hd,actual_front_clock₁ ha hd hγ]
    ring
  have an : nodes A 1-nodes A 0≠0 := by
    rw [dn]
    exact mul_ne_zero hγ (actual_front_local_reads ho ha hd hγ).first_ne
  have s1 : reflectedClock A 1-γ≠0 := by
    intro h
    have p := (sub_eq_zero.mp h).trans c0.symm
    change 1-nodes A 1=1-nodes A 0 at p
    exact an (by linear_combination -p)
  have r1 := (mul_eq_zero.mp (actual_rear_support_of_kappa_zero ho ha hd hγ kr 1)).resolve_left s1
  have w := weighted_D₂_read ho ha hd hγ 1
  rw [r1,mul_zero] at w
  have g1 := (mul_eq_zero.mp w).resolve_left b1
  rw [raw_front_second_seed ho ha hd hγ] at g1
  exact (mul_eq_zero.mp g1).resolve_left (pow_ne_zero 2 hγ)

/-- All-live visible A/A requires both first-neighbor scalar
Kappa values to be nonzero, even with repeat clocks. -/
theorem actual_AA_kappa_guards (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (vis : weightedSeed A b≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    arithmeticKappa (frontFirstGap γ A)≠0 ∧ arithmeticKappa (rearFirstGap γ A)≠0 := by
  have kf : arithmeticKappa (frontFirstGap γ A)≠0 := by
    intro k
    obtain ⟨z,kr⟩ := actual_kappa_zero_front_forces_rear ho ha hd hγ vis k
    have q := (actual_causal_QP ho ha hd hγ true true hf ⟨hb 5,hr⟩).1
    change causalQ γ⁻¹ (causalPhaseCoeffs (frontFirstGap γ A) true)
      (causalPhaseCoeffs (rearFirstGap γ A) true)=0 at q
    rw [A_causal_coeffs,A_causal_coeffs,z] at q
    exact no_AA_Q_at_two_of_kappa_zero _ _ k kr q
  have kr : arithmeticKappa (rearFirstGap γ A)≠0 := fun k =>
    kf (actual_kappa_zero_rear_forces_front ho ha hd hγ (hb 0) (hb 1) k)
  exact ⟨kf,kr⟩

/-- Both actual neighboring seeds are nonzero: no distinct-clock
hypothesis or finite receipt is used. -/
theorem actual_AA_second_seed_guards (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0) (vis : weightedSeed A b≠0)
    (hb : ∀ i,b i≠0) (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0) :
    seed γ⁻¹ A 1≠0 ∧ seed γ⁻¹ A 6≠0 := by
  obtain ⟨kf,kr⟩ := actual_AA_kappa_guards ho ha hd hγ vis hb hf hr
  have face := actual_arithmetic_face_of_visible_taps ho ha hd hγ vis hf hr
  have h1 : seed γ⁻¹ A 1=arithmeticKappa (frontFirstGap γ A) := face.frontRead.seed1
  have h6 : (endScale γ⁻¹ A)⁻¹*seed γ⁻¹ A 6=arithmeticKappa (rearFirstGap γ A) :=
    face.rearRead.seed1
  exact ⟨fun e => kf (h1.symm.trans e),fun e => kr (by rw [e,mul_zero] at h6; exact h6.symm)⟩

#print axioms arithmeticCoeffs_of_kappa_zero
#print axioms no_AA_Q_at_two_of_kappa_zero
#print axioms actual_front_support_of_kappa_zero
#print axioms actual_rear_support_of_kappa_zero
#print axioms actual_AA_second_seed_guards

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
