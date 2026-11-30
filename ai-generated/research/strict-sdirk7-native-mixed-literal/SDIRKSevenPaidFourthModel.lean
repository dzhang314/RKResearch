module
public import SDIRKSevenScalarCrossContacts
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Paid actual strict fourth advances, before choosing the endpoint detector -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Reverse
open SDIRKSix
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K}

private abbrev Stage (K : Type*) := Fin 8 → K

private def wquad (w : ℕ → Stage K) (q : Fin 3 → K) : Stage K :=
  q 0 • w 0 + q 1 • w 1 + q 2 • w 2

private def wcubic (w : ℕ → Stage K) (q : Fin 4 → K) : Stage K :=
  q 0 • w 0 + q 1 • w 1 + q 2 • w 2 + q 3 • w 3

def cubicRead (q : Fin 4 → K) (x : K) : K := q 0+q 1*x+q 2*x^2+q 3*x^3

def arithAdvanceRead (v x : K) : K := cubicRead (causalAdvance (arithmeticCoeffs v)) x

private def paidDefect (T : Stage K →ₗ[K] Stage K) (w : ℕ → Stage K) (j : ℕ) : Stage K :=
  T (w j)-((((j+1:ℕ):K)⁻¹) • w (j+1)-w j)

private def quadBank (T : Stage K →ₗ[K] Stage K) (w : ℕ → Stage K) (v p q : K) : Stage K :=
  p • T (T (w 0)) + q • wquad w (![1+v,-(2+v),1] : Fin 3 → K)

private theorem bank_offset (T : Stage K →ₗ[K] Stage K) (w : ℕ → Stage K) (v p q : K) :
    quadBank T w v p q-wquad w (causalCoeffs v p q)
      = p • (T (paidDefect T w 0)+paidDefect T w 1-paidDefect T w 0) := by
  funext i
  simp only [quadBank,wquad,paidDefect,map_sub,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  norm_num [causalCoeffs]
  ring

private theorem quad_advance_offset
    (T : Stage K →ₗ[K] Stage K) (w : ℕ → Stage K) (q : Fin 3 → K) :
    T (wquad w q)-wcubic w (causalAdvance q)=
      q 0 • paidDefect T w 0+q 1 • paidDefect T w 1+q 2 • paidDefect T w 2 := by
  funext i
  simp only [wquad,wcubic,paidDefect,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  norm_num [causalAdvance,div_eq_mul_inv]
  ring

private theorem fourth_model_join
    (T : Stage K →ₗ[K] Stage K) (w : ℕ → Stage K) (v p q : K)
    (M N : Submodule K (Stage K)) (inc : M≤N) (step : M≤N.comap T)
    (d0 : paidDefect T w 0∈M) (d1 : paidDefect T w 1∈M)
    (d2 : paidDefect T w 2∈N) (d0step : T (paidDefect T w 0)∈M) :
    T (quadBank T w v p q)-wcubic w (causalAdvance (causalCoeffs v p q))∈N := by
  let h := causalCoeffs v p q
  have qdiff : quadBank T w v p q-wquad w h∈M := by
    change quadBank T w v p q-wquad w (causalCoeffs v p q)∈M
    rw [bank_offset]
    exact M.smul_mem _ (M.sub_mem (M.add_mem d0step d1) d0)
  have adiff : T (wquad w h)-wcubic w (causalAdvance h)∈N := by
    rw [quad_advance_offset]
    exact N.add_mem (N.add_mem (N.smul_mem _ (inc d0)) (N.smul_mem _ (inc d1))) (N.smul_mem _ d2)
  have ad := N.add_mem (step qdiff) adiff
  rw [map_sub,sub_add_sub_cancel] at ad
  exact ad

private def frontPowers (z : K) (A : Matrix (Fin 8) (Fin 8) K) (j : ℕ) : Stage K :=
  fun i => (clock z A i)^j

private def rearPowers (z : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Stage K) (j : ℕ) : Stage K :=
  fun i => b i*(z*reflectedClock A i)^j

omit [CharZero K] in
private theorem front_pow_scale (z : K) (A : Matrix (Fin 8) (Fin 8) K) (j : ℕ) :
    frontPowers z A j=z^j • (nodes A)^j := by
  funext i
  simp [frontPowers,clock_scale,mul_pow,smul_eq_mul]

omit [CharZero K] in
private theorem rear_pow_scale (z : K) (A : Matrix (Fin 8) (Fin 8) K) (b : Stage K) (j : ℕ) :
    rearPowers z A b j=z^j • reflectedStageWeight A b j := by
  funext i
  simp only [rearPowers,reflectedStageWeight,mul_pow,Pi.smul_apply,smul_eq_mul]
  ring

private theorem front_power_defect (z : K) (j : ℕ) :
    paidDefect (Op.eval A (Op.N z)) (frontPowers z A) j∈zeroSpace A (j+1) := by
  have dn : ((j+1:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have eq : paidDefect (Op.eval A (Op.N z)) (frontPowers z A) j=
      (z^(j+1)/((j+1:ℕ):K)) • monomialStageDefect A j := by
    unfold paidDefect
    simp only [front_pow_scale,map_smul]
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Op.eval_N_at,monomialStageDefect,mat_apply,nodes,Pi.mul_apply,Pi.pow_apply,pow_succ]
    field_simp [dn]; ring
  rw [eq]
  exact (zeroSpace A (j+1)).smul_mem _ (monomialStageDefect_mem A j)

private theorem rear_power_defect (ho : HasOrder 7 A b) (z : K) (j d : ℕ)
    (budget : d+j+2≤7) :
    paidDefect (Op.evalAdj A (Op.N z)) (rearPowers z A b) j∈annih (treeSpace A d) := by
  have dn : ((j+1:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have eq : paidDefect (Op.evalAdj A (Op.N z)) (rearPowers z A b) j=
      (z^(j+1)/((j+1:ℕ):K)) • reflectedStageRow A b j := by
    unfold paidDefect
    simp only [rear_pow_scale,map_smul]
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Op.evalAdj_N_at,reflectedStageRow,
      reflectedStageWeight,mat_apply,pow_succ]
    field_simp [dn]; ring
  rw [eq]
  exact (annih (treeSpace A d)).smul_mem _
    (mem_annih.mpr (fun _ hv => reflectedStageRow_treeSpace ho d j budget hv))

private theorem front_strict_step (z : K) (d : ℕ) :
    zeroSpace A d≤(zeroSpace A (d+1)).comap (Op.eval A (Op.N z)) := by
  intro f hf
  change z • mat A f-f∈zeroSpace A (d+1)
  exact (zeroSpace A (d+1)).sub_mem
    ((zeroSpace A (d+1)).smul_mem _ (mat_zeroSpace_charZero A d hf))
    (zeroSpace_mono A (by omega : d≤d+1) hf)

omit [CharZero K] in
private theorem rear_strict_step (z : K) (d : ℕ) :
    annih (treeSpace A (d+1))≤(annih (treeSpace A d)).comap (Op.evalAdj A (Op.N z)) := by
  intro f hf
  change z • mat A.transpose f-f∈annih (treeSpace A d)
  exact (annih (treeSpace A d)).sub_mem ((annih (treeSpace A d)).smul_mem _
    (annih_map_transpose (mat_treeSpace A d) (Submodule.mem_map_of_mem hf)))
    (annih_antitone (treeSpace_mono A (by omega : d≤d+1)) hf)

omit [CharZero K] in
private theorem actual_front_bank_eq (z v p q : K) :
    Op.eval A (borderLift false z v p q) 1=
      quadBank (Op.eval A (Op.N z)) (frontPowers z A) v p q := by
  have w0 : frontPowers z A 0=1 := by ext i; simp [frontPowers]
  funext i
  rw [front_lift_apply]
  simp only [quadBank,wquad,w0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change p*Op.eval A (Op.N z) (Op.eval A (Op.N z) 1) i+
        q*((clock z A i-1)*(clock z A i-(1+v)))=_
  norm_num [frontPowers,Pi.one_apply]; ring_nf; simp

omit [CharZero K] in
private theorem actual_rear_bank_eq (z v p q : K) :
    Op.evalAdj A (borderLift true z v p q) b=
      quadBank (Op.evalAdj A (Op.N z)) (rearPowers z A b) v p q := by
  have w0 : rearPowers z A b 0=b := by ext i; simp [rearPowers]
  funext i
  rw [rear_lift_apply]
  simp only [quadBank,wquad,w0,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change p*Op.evalAdj A (Op.N z) (Op.evalAdj A (Op.N z) b) i+
        q*((z*reflectedClock A i-1)*(z*reflectedClock A i-(1+v)))*b i=_
  norm_num [rearPowers]
  ring

/-- The actual forward quartic cut differs from its cubic model by an
actual pure grade-three column. It uses no order hypothesis, tap
hypothesis, or assumed clocks. -/
theorem actual_front_fourth_model (z v p q : K) :
    Op.eval A (Op.N z) (Op.eval A (borderLift false z v p q) 1)-
      (fun i => cubicRead (causalAdvance (causalCoeffs v p q)) (clock z A i))∈zeroSpace A 3 := by
  rw [actual_front_bank_eq]
  have model : wcubic (frontPowers z A) (causalAdvance (causalCoeffs v p q))=
      fun i => cubicRead (causalAdvance (causalCoeffs v p q)) (clock z A i) := by
    funext i
    simp [wcubic,frontPowers,cubicRead,smul_eq_mul]
  rw [← model]
  exact fourth_model_join _ _ v p q _ _ (zeroSpace_mono A (by decide : 2≤3))
    (front_strict_step z 2) (zeroSpace_mono A (by decide : 1≤2) (front_power_defect z 0))
    (front_power_defect z 1) (front_power_defect z 2)
    (front_strict_step z 1 (front_power_defect z 0))

/-- The actual weighted rear quartic cut differs from its reflected
cubic model by an actual E3-annihilator row. Original ordinary order
pays the successive monomial grades 5/4/3; no reversed order is used. -/
theorem actual_rear_fourth_model (ho : HasOrder 7 A b) (z v p q : K) :
    Op.evalAdj A (Op.N z) (Op.evalAdj A (borderLift true z v p q) b)-
      (fun i => b i*cubicRead (causalAdvance (causalCoeffs v p q))
        (z*reflectedClock A i))∈annih (treeSpace A 3) := by
  rw [actual_rear_bank_eq]
  have model : wcubic (rearPowers z A b) (causalAdvance (causalCoeffs v p q))=
      fun i => b i*cubicRead (causalAdvance (causalCoeffs v p q)) (z*reflectedClock A i) := by
    funext i
    simp [wcubic,rearPowers,cubicRead,smul_eq_mul]
    ring
  rw [← model]
  exact fourth_model_join _ _ v p q _
    _ (annih_antitone (treeSpace_mono A (by decide : 3≤4)))
    (rear_strict_step z 3) (rear_power_defect ho z 0 4 (by decide))
    (rear_power_defect ho z 1 4 (by decide)) (rear_power_defect ho z 2 3 (by decide))
    (rear_strict_step z 4 (rear_power_defect ho z 0 5 (by decide)))

#print axioms actual_front_fourth_model
#print axioms actual_rear_fourth_model

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
