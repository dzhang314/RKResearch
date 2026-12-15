module

public import RKCert.ReviewedNative.Chronological.BandRank
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # Actual consecutive powers from a paid residual band

Factorials turn the divided-power bank into the consecutive inputs of a
shifted chain. Three genuine consecutive columns cannot all vanish
through a prefix that already sees every shared error. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix
open scoped Matrix

variable {K : Type*} [Field K] {d g : ℕ}

/-- Ordinary, rather than divided, powers in the original band rows. -/
@[expose] def ResidualBand.powerColumn (P : ResidualBand K d g) (j : Fin (d+1)) :
    Fin (d+1) → K :=
  (j.val.factorial : K) • (fun i => P.h i j)

/-- The same W pays both relations, including the primitive equation on
the final column. The positive integers are used only to keep the
rescaling nonzero and read the isolated origin. -/
theorem ResidualBand.power_relations (P : ResidualBand K d g)
    (anchor : P.x 0 = 0) (origin : ∀ w ∈ P.W, w 0 = 0)
    (units : ∀ k : ℕ, 0 < k → k ≤ d → (k:K) ≠ 0) (top : P.TopPaid) :
    (∀ j : Fin (d+1), P.powerColumn j ≠ 0) ∧
    (∀ j : Fin (d+1), j ≠ 0 → P.powerColumn j 0 = 0) ∧
    (∀ j : Fin d, P.powerColumn j.succ - P.x * P.powerColumn j.castSucc ∈ P.W) ∧
    (∀ j : Fin (d+1),
      ((j.val+1 : ℕ) : K) • P.primitiveMatrix.mulVecLin (P.powerColumn j) -
        P.x * P.powerColumn j ∈ P.W) := by
  have fac (n : ℕ) (hn : n ≤ d) : (n.factorial : K) ≠ 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ,Nat.cast_mul]
      exact mul_ne_zero (units _ (Nat.succ_pos _) hn) (ih (by omega))
  let M : Matrix (Fin (d+1)) (Fin (d+1)) K := Matrix.of P.h
  have minj : Function.Injective (fun v : Fin (d+1) → K => M *ᵥ v) :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.vecMul_injective_iff_isUnit.mp
      (Matrix.vecMul_injective_iff.mpr P.independent))
  refine ⟨?_,?_,?_,?_⟩
  · intro j h
    have col : M.col j=0 := by
      funext i
      have z := congrFun h i
      change (j.val.factorial : K) * P.h i j=0 at z
      exact (mul_eq_zero.mp z).resolve_left (fac _ (by omega))
    have eq := minj (by rw [Matrix.mulVec_single_one, col, Matrix.mulVec_zero] :
      M *ᵥ (Pi.single j 1) = M *ᵥ 0)
    exact one_ne_zero (by simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun eq j)
  · intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j =>
      have h := origin _ (P.clockDefect j)
      change ((j.val+1 : ℕ) : K)*P.h 0 j.succ - P.x 0*P.h 0 j.castSucc=0 at h
      rw [anchor,zero_mul,sub_zero] at h
      change (j.succ.val.factorial : K)*P.h 0 j.succ=0
      rw [(mul_eq_zero.mp h).resolve_left (units _ (by omega) (by omega)),mul_zero]
  · intro j
    have h := P.W.smul_mem (j.val.factorial : K) (P.clockDefect j)
    convert h using 1
    funext i
    change (j.succ.val.factorial : K) * P.h i j.succ - P.x i * ((j.val.factorial : K) * P.h i j.castSucc) =
      (j.val.factorial : K) * (((j.val+1 : ℕ) : K)*P.h i j.succ-P.x i*P.h i j.castSucc)
    rw [Fin.val_succ,Nat.factorial_succ, Nat.cast_mul]
    ring
  · have paid (j : Fin (d+1)) :
        (fun i => ((j.val+1 : ℕ) : K) * (∑ k, P.B i k * P.h k j) -
          P.x i * P.h i j) ∈ P.W := by
      cases j using Fin.lastCases with
      | last => exact top
      | cast j =>
        have h := P.W.sub_mem (P.clockDefect j)
          (P.W.smul_mem ((j.val+1 : ℕ) : K) (P.primDefect j))
        convert h using 1
        funext i
        change ((j.val+1 : ℕ) : K) * (∑ k, P.B i k * P.h k j.castSucc) - P.x i * P.h i j.castSucc =
          (((j.val+1 : ℕ) : K) * P.h i j.succ - P.x i * P.h i j.castSucc) -
            ((j.val+1 : ℕ) : K) * (P.h i j.succ - ∑ k, P.B i k * P.h k j.castSucc)
        ring
    intro j
    rw [powerColumn,map_smul]
    have q := P.W.smul_mem (j.val.factorial : K) (paid j)
    convert q using 1
    funext i
    change ((j.val+1 : ℕ) : K) * ((j.val.factorial : K) * (∑ k, P.B i k * P.h k j)) -
      P.x i * ((j.val.factorial : K) * P.h i j) =
      (j.val.factorial : K) * (((j.val+1 : ℕ) : K) * (∑ k, P.B i k * P.h k j) - P.x i * P.h i j)
    ring

private theorem disagreement_at_first_live {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (tri : ∀ i j, i.val < j.val → M i j = 0) {u v w : Fin n → K}
    (nv : v ≠ 0) (uv : v = x*u) (vw : w = x*v)
    (a : K) (pv : a • M.mulVecLin v = x*v) (pw : (a+1) • M.mulVecLin w = x*w) :
    False := by
  classical
  have nonzero : ∃ k : ℕ, ∃ i : Fin n, i.val=k ∧ v i ≠ 0 := by
    by_contra! h
    exact nv (funext fun i => h i.val i rfl)
  obtain ⟨i,eq,vi⟩ := Nat.find_spec nonzero
  have old (j : Fin n) (hj : j.val < i.val) : v j=0 := by
    by_contra! z
    exact Nat.find_min nonzero (eq ▸ hj) ⟨j,rfl,z⟩
  have clock : x i ≠ 0 := by
    intro z
    apply vi
    rw [uv,Pi.mul_apply,z,zero_mul]
  have wi : w i ≠ 0 := by rw [vw,Pi.mul_apply]; exact mul_ne_zero clock vi
  have diag (f : Fin n → K) (zero : ∀ j : Fin n, j.val < i.val → f j=0) :
      M.mulVecLin f i = M i i*f i := by
    change (∑ j, M i j*f j) = _
    exact Finset.sum_eq_single i (fun j _ ne => by
      by_cases lt : i.val < j.val
      · rw [tri _ _ lt,zero_mul]
      · rw [zero j (lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun z => ne (Fin.ext z))),mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim)
  have ev := congrFun pv i
  have ew := congrFun pw i
  rw [Pi.smul_apply,smul_eq_mul,diag v old,Pi.mul_apply,← mul_assoc] at ev
  rw [Pi.smul_apply,smul_eq_mul,diag w (fun j hj => by rw [vw,Pi.mul_apply,old j hj,mul_zero]),
    Pi.mul_apply,← mul_assoc] at ew
  have aa := mul_right_cancel₀ vi ev
  have bb := mul_right_cancel₀ wi ew
  apply clock
  have z : M i i = 0 := by calc
    M i i = (a+1)*M i i-a*M i i := by ring
    _ = 0 := by rw [aa,bb,sub_self]
  rw [← aa,z,mul_zero]

/-- Three actual consecutive inputs cannot all vanish through a cut
that already sees every W-error. No nonzero clock need be assumed of
the first input: the second, being a clock multiple, starts at one. -/
theorem ResidualBand.power_no_three (P : ResidualBand K d g)
    (anchor : P.x 0 = 0) (origin : ∀ w ∈ P.W, w 0 = 0)
    (units : ∀ k : ℕ, 0 < k → k ≤ d → (k:K) ≠ 0) (top : P.TopPaid)
    (tri : ∀ i j, i.val < j.val → P.B i j=0) (b : ℕ)
    (visible : ∀ w ∈ P.W, (∀ i : Fin (d+1), i.val < b → w i=0) → w=0)
    {j : ℕ} (bound : j+2 ≤ d) :
    let a₀ : Fin (d+1) := ⟨j,by omega⟩
    let a₁ : Fin (d+1) := ⟨j+1,by omega⟩
    let a₂ : Fin (d+1) := ⟨j+2,by omega⟩
    ¬ (∀ i : Fin (d+1), i.val<b →
      P.powerColumn a₀ i=0 ∧ P.powerColumn a₁ i=0 ∧ P.powerColumn a₂ i=0) := by
  intro a₀ a₁ a₂ zero
  obtain ⟨nz,_,clock,prim⟩ := P.power_relations anchor origin units top
  let M := P.primitiveMatrix
  have cl (k : Fin d) (h : ∀ i : Fin (d+1), i.val<b →
      P.powerColumn k.succ i=0 ∧ P.powerColumn k.castSucc i=0) :
      P.powerColumn k.succ = P.x * P.powerColumn k.castSucc := by
    apply sub_eq_zero.mp
    apply visible _ (clock k)
    intro i hi
    obtain ⟨a,b⟩ := h i hi
    rw [Pi.sub_apply,Pi.mul_apply,a,b,mul_zero,sub_self]
  have pr (k : Fin (d+1)) (h : ∀ i : Fin (d+1), i.val<b → P.powerColumn k i=0) :
      ((k.val+1 : ℕ) : K) • M.mulVecLin (P.powerColumn k) = P.x*P.powerColumn k := by
    apply sub_eq_zero.mp
    apply visible _ (prim k)
    intro i hi
    have z : M.mulVecLin (P.powerColumn k) i=0 := by
      change (∑ j, P.B i j * P.powerColumn k j)=0
      apply Finset.sum_eq_zero
      intro j _
      by_cases ok : j.val<b
      · rw [h j ok,mul_zero]
      · rw [tri _ _ (hi.trans_le (Nat.le_of_not_gt ok)),zero_mul]
    rw [Pi.sub_apply,Pi.smul_apply,z,smul_zero,Pi.mul_apply,h i hi,mul_zero,sub_self]
  have uv : P.powerColumn a₁ = P.x*P.powerColumn a₀ :=
    cl ⟨j,by omega⟩ (fun i hi => ⟨(zero i hi).2.1,(zero i hi).1⟩)
  have vw : P.powerColumn a₂ = P.x*P.powerColumn a₁ :=
    cl ⟨j+1,by omega⟩ (fun i hi => ⟨(zero i hi).2.2,(zero i hi).2.1⟩)
  have pv := pr a₁ (fun i hi => (zero i hi).2.1)
  have pw := pr a₂ (fun i hi => (zero i hi).2.2)
  have shift : ((a₂.val+1 : ℕ) : K) = ((a₁.val+1 : ℕ) : K)+1 := by
    change ((j+3 : ℕ) : K) = ((j+2 : ℕ) : K)+1
    simp [show j+3 = (j+2)+1 by omega]
  rw [shift] at pw
  exact disagreement_at_first_live M P.x tri (nz a₁) uv vw _ pv pw

end RKResearch.Certified.Graded.Chronological
