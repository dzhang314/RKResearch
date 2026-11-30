module
public import SDIRKSevenActualTwoEndedPhases
public import RKCert.ReviewedNative.SDIRKSixWords
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Generic supported word pairing on the two literal banks -/
namespace RKResearch.Certified.Graded.SDIRKSix.Op

open RKResearch Reverse
open scoped Matrix BigOperators

variable {K : Type*} [Field K] {n : ℕ}

/-- Transpose the original actual column operators; multiplication reverses
the order of application. No weighted inverse or rear tableau is used. -/
def evalAdj (A : Matrix (Fin n) (Fin n) K) : Op K → (Fin n → K) →ₗ[K] (Fin n → K)
  | .ident => LinearMap.id
  | .prim => mat A.transpose
  | .clock => diag (nodes A)
  | .sub u v => evalAdj A u-evalAdj A v
  | .mul u v => (evalAdj A v).comp (evalAdj A u)
  | .scale k u => k • evalAdj A u

private lemma row_sub_left (p q v : Fin n → K) : row (p-q) v=row p v-row q v := by
  simp only [row_apply,sub_dotProduct]

private lemma row_smul_left (k : K) (p v : Fin n → K) : row (k • p) v=k*row p v := by
  simp only [row_apply,smul_dotProduct,smul_eq_mul]

theorem row_evalAdj (A : Matrix (Fin n) (Fin n) K) (g : Op K) (p q : Fin n → K) :
    row (evalAdj A g p) q=row p (eval A g q) := by
  induction g generalizing p q with
  | ident => rfl
  | prim => exact row_mat_transpose A p q
  | clock => exact row_diag _ _ _
  | sub u v hu hv =>
    change row (evalAdj A u p-evalAdj A v p) q=row p (eval A u q-eval A v q)
    rw [row_sub_left,hu,hv,map_sub]
  | mul u v hu hv =>
    change row (evalAdj A v (evalAdj A u p)) q=row p (eval A u (eval A v q))
    rw [hv,hu]
  | scale k u hu =>
    change row (k • evalAdj A u p) q=row p (k • eval A u q)
    rw [row_smul_left,hu,map_smul,smul_eq_mul]

lemma eval_N_at (A : Matrix (Fin n) (Fin n) K) (z : K) (f : Fin n → K) (i : Fin n) :
    eval A (N z) f i=z*mat A f i-f i := rfl

lemma evalAdj_N_at (A : Matrix (Fin n) (Fin n) K) (z : K) (f : Fin n → K) (i : Fin n) :
    evalAdj A (N z) f i=z*mat A.transpose f i-f i := rfl

end RKResearch.Certified.Graded.SDIRKSix.Op

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch SDIRKSix
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

def clearsFront (k : ℕ) (f : Fin 8 → K) : Prop := ∀ i : Fin 8, i.val<k → f i=0

def clearsRear (k : ℕ) (f : Fin 8 → K) : Prop := ∀ i : Fin 8, k ≤ i.val → f i=0

lemma transpose_pivot_of_future_zero (ha : A.IsLowerTriangular) (f : Fin 8 → K)
    (i : Fin 8) (h : ∀ j, i < j → f j=0) :
    mat A.transpose f i=A i i*f i := by
  change (∑ j : Fin 8, A j i*f j)=_
  rw [Finset.sum_eq_single i]
  · intro j _ neq
    rcases lt_or_gt_of_ne neq with t | t
    · rw [@ha j i t,zero_mul]
    · rw [h j t,mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ i)).elim

theorem front_N_clears_more (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {k : ℕ} {f : Fin 8 → K} (h : clearsFront k f) :
    clearsFront (k+1) (Op.eval A (Op.N γ⁻¹) f) := by
  intro i hi
  have old (j : Fin 8) (hj : j < i) : f j=0 := by
    apply h j
    change j.val < i.val at hj
    omega
  rw [Op.eval_N_at,mat_apply,lowerTriangular_mulVec_pivot ha i f old,hd,←mul_assoc,
    inv_mul_cancel₀ hγ,one_mul,sub_self]

theorem rear_N_clears_more (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    {k : ℕ} {f : Fin 8 → K} (h : clearsRear (k+1) f) :
    clearsRear k (Op.evalAdj A (Op.N γ⁻¹) f) := by
  intro i hi
  have old (j : Fin 8) (hj : i < j) : f j=0 := by
    apply h j
    change i.val < j.val at hj
    omega
  rw [Op.evalAdj_N_at,transpose_pivot_of_future_zero ha f i old,hd,←mul_assoc,
    inv_mul_cancel₀ hγ,one_mul,sub_self]

/-- Degree-one lift by actual strict integration or by a marked clock. -/
def crossingAdvance (z a : K) (useClock : Bool) : Op K :=
  if useClock then .sub (Op.X z) (.scale a .ident) else Op.N z

omit [Field K] in
lemma height_crossingAdvance (z a : K) (useClock : Bool) :
    Op.height (crossingAdvance z a useClock)=1 := by cases useClock <;> rfl

lemma eval_clock_shift (z a : K) (f : Fin 8 → K) (i : Fin 8) :
    Op.eval A (.sub (Op.X z) (.scale a .ident)) f i=(clock z A i-a)*f i := by
  change z*(nodes A i*f i)-a*f i=_
  rw [clock_scale]
  change _=(z*nodes A i-a)*f i
  ring

lemma evalAdj_clock_shift (z a : K) (f : Fin 8 → K) (i : Fin 8) :
    Op.evalAdj A (.sub (Op.X z) (.scale a .ident)) f i=(clock z A i-a)*f i :=
  eval_clock_shift z a f i

/-- Actual paired word; rear chronological advancement is in the opposite
position because it acts on the original row as the algebraic transpose. -/
def crossingWord (z a c : K) (left right : Op K) (frontClock rearClock : Bool) : Op K :=
  .mul right (.mul (crossingAdvance z c rearClock)
    (.mul (crossingAdvance z a frontClock) left))

theorem crossing_advance_front (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) {f : Fin 8 → K} (hf : clearsFront 3 f) (mode : Bool) :
    clearsFront 4 (Op.eval A (crossingAdvance γ⁻¹ (clock γ⁻¹ A 3) mode) f) := by
  cases mode
  · exact front_N_clears_more ha hd hγ hf
  · intro i hi
    change Op.eval A (.sub (Op.X γ⁻¹) (.scale (clock γ⁻¹ A 3) .ident)) f i=0
    rw [eval_clock_shift]
    by_cases old : i.val<3
    · rw [hf i old,mul_zero]
    · have e : i=(3:Fin 8) := Fin.ext (by change i.val=3; omega)
      rw [e,sub_self,zero_mul]

theorem crossing_advance_rear (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) {f : Fin 8 → K} (hf : clearsRear 5 f) (mode : Bool) :
    clearsRear 4 (Op.evalAdj A (crossingAdvance γ⁻¹ (clock γ⁻¹ A 4) mode) f) := by
  cases mode
  · exact rear_N_clears_more ha hd hγ hf
  · intro i hi
    change Op.evalAdj A (.sub (Op.X γ⁻¹) (.scale (clock γ⁻¹ A 4) .ident)) f i=0
    rw [evalAdj_clock_shift]
    by_cases old : 5 ≤ i.val
    · rw [hf i old,mul_zero]
    · have e : i=(4:Fin 8) := Fin.ext (by change i.val=4; omega)
      rw [e,sub_self,zero_mul]

lemma row_zero_of_split {f r : Fin 8 → K} (hf : clearsFront 4 f)
    (hr : clearsRear 4 r) : row r f=0 := by
  rw [row_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i.val<4
  · rw [hf i h,mul_zero]
  · rw [hr i (Nat.le_of_not_gt h),zero_mul]

/-- Shared entry for all four causal cuts: first three / last three
supported degree-two lifts, actual chronological fourth reads, then
evaluation by the generic ordinary paid word theorem. -/
theorem actual_four_supported_expectations
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (left right : Op K) (hl : Op.height left≤2) (hr : Op.height right≤2)
    (hleft : clearsFront 3 (Op.eval A left 1)) (hright : clearsRear 5 (Op.evalAdj A right b))
    (mf mr : Bool) :
    Op.expectation (crossingWord γ⁻¹ (clock γ⁻¹ A 3) (clock γ⁻¹ A 4) left right mf mr)=0 := by
  let cf := crossingAdvance γ⁻¹ (clock γ⁻¹ A 3) mf
  let cr := crossingAdvance γ⁻¹ (clock γ⁻¹ A 4) mr
  let E := crossingWord γ⁻¹ (clock γ⁻¹ A 3) (clock γ⁻¹ A 4) left right mf mr
  have budget : Op.height E+1≤7 := by
    change Op.height right+(Op.height cr+(Op.height cf+Op.height left))+1≤7
    rw [height_crossingAdvance,height_crossingAdvance]
    omega
  change Op.expectation E=0
  rw [←Op.expectation_eq ho E budget]
  change row b (Op.eval A right (Op.eval A cr (Op.eval A cf (Op.eval A left 1))))=0
  rw [←Op.row_evalAdj A right,←Op.row_evalAdj A cr]
  apply row_zero_of_split
  · exact crossing_advance_front ha hd hγ hleft mf
  · exact crossing_advance_rear ha hd hγ hright mr

#print axioms actual_four_supported_expectations

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
