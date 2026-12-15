module

public import RKCert.ReviewedNative.Chronological.DIRKWordSixIndependentBranch
public import RKCert.ReviewedNative.Chronological.DIRKWordSixMinor
public import RKCert.ReviewedNative.Chronological.DIRKWordSixExit
public import RKCert.ReviewedNative.Chronological.DIRKReflectedSixScan

import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open RKResearch Reverse Module
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- Either reflected incoming rank cap makes the same paid
minor singular at the first retained coordinate of the reverse
scan. This does not assume a small exit from grade six. -/
theorem reflected_word_six_minor_of_dim_caps {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (small : finrank K (primitiveBack A b 5) ≤ finrank K (primitiveBack A b 3)+3 ∨
      finrank K (primitiveBack A b 5) ≤ finrank K (primitiveBack A b 4)+1) :
    let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
    let F (j : ℕ) := (primitiveBack A b j).map ρ
    let T := ρ.comp ((mat A.transpose).comp ρ)
    let f (j : Fin 6) := ρ (reflectedStageWeight A b (j.val+1))
    ∃ C : WeakRowCompression (d:=5) (fun j => normalize (F 5) (f j)) ((normalize (F 5)).comp T),
      let i := C.label 0
      let a (j : Fin 6) := normalize (F 5) (f j) i
      (Matrix.of fun j : Fin 4 =>
        ![a j.succ.castSucc-(ρ (reflectedClock A)) i*a j.castSucc.castSucc,
          a j.succ.castSucc/((j.val+2 : ℕ) : K),
          a j.succ.succ/((j.val+3 : ℕ) : K),
          a j.succ.succ/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 := by
  let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
  let F (j : ℕ) := (primitiveBack A b j).map ρ
  let T := ρ.comp ((mat A.transpose).comp ρ)
  let x := ρ (reflectedClock A)
  let h (j : ℕ) := ρ (reflectedStageWeight A b j)
  obtain ⟨rank₀,advance,clock,seed,weak,⟨C⟩⟩ := reflected_word_six_scan_and_transport ha ho hp
  have rank (j : ℕ) : finrank K (F j) = finrank K (primitiveBack A b j) := rank₀ j
  have cap : finrank K (F 5) ≤ finrank K (F 3)+3 ∨ finrank K (F 5) ≤ finrank K (F 4)+1 := by
    rw [rank 5,rank 3,rank 4]
    exact small
  have mono : Monotone F := monotone_nat_of_le_succ (fun j => (advance j).1)
  have units (n : ℕ) (pos : 0 < n) (bound : n ≤ p) : (n : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos bound).ne_zero
  have step (j : ℕ) (paid : j < p) :
      T (h j)-(((j+1 : ℕ) : K)⁻¹) • h (j+1) ∈ F j := by
    have native : ((j+1 : ℕ) : K) • T (h j)-h (j+1) ∈ F j := seed j
    have scaled := (F j).smul_mem (((j+1 : ℕ) : K)⁻¹) native
    rwa [smul_sub,smul_smul,inv_mul_cancel₀ (units _ (by omega) (by omega)),one_smul] at scaled
  refine ⟨C,?_⟩
  exact six_head_minor_of_paid_scan (F 3) (F 4) (F 5) (mono (by decide)) (mono (by decide))
    cap T weak x (advance 3).2.1 (advance 3).2.2 (advance 4).2.1 (advance 4).2.2
    (fun j => h (j.val+1)) C (fun j => clock (j.val+1))
    (fun j => mono (by have := j.isLt; omega) (step (j.val+1) (by have := j.isLt; omega)))
    (step 5 (by omega)) units (by omega)


/-- The reflected rank-one exit on an already chosen scan uses the
same weighted input columns, including their constant-weight anchor.
Its zero-clock uniqueness also concerns two later retained rows. -/
theorem reflected_word_six_common_exit {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (small : finrank K (primitiveBack A b 6) ≤ finrank K (primitiveBack A b 5)+1) :
    let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
    let F (j : ℕ) := (primitiveBack A b j).map ρ
    let T := ρ.comp ((mat A.transpose).comp ρ)
    let f (j : Fin 7) := normalize (F 5) (ρ (reflectedStageWeight A b (j.val+1)))
    ∀ C : WeakRowCompression (d:=5) (fun j => f j.castSucc) ((normalize (F 5)).comp T),
      let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
      let x (i : Fin 6) := (ρ (reflectedClock A)) (C.label i)
      let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
      ∃ u w a : Fin 6 → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i * P j.castSucc i + u i*w j) ∧
        (∀ i j, P j.succ i = n j*((∑ l, C.B i l * P j.castSucc l) + u i*a j)) ∧
        (∀ i j, n j*((∑ l, C.B i l * P j.castSucc l) - u i*C.B 0 0*P j.castSucc 0) =
          x i*P j.castSucc i-x 0*u i*P j.castSucc 0) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ i j, x i = 0 → x j = 0 → i = j) := by
  let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
  let F (j : ℕ) := (primitiveBack A b j).map ρ
  let T := ρ.comp ((mat A.transpose).comp ρ)
  let x := ρ (reflectedClock A)
  let h (j : ℕ) := ρ (reflectedStageWeight A b j)
  obtain ⟨rank₀,advance,clock,seed,_,_⟩ := reflected_word_six_scan_and_transport ha ho hp
  have r (j : ℕ) : finrank K (F j) = finrank K (primitiveBack A b j) := rank₀ j
  have cap : finrank K (F 6) ≤ finrank K (F 5)+1 := by rw [r 6,r 5]; exact small
  have mono : Monotone F := monotone_nat_of_le_succ (fun j => (advance j).1)
  have units (n : ℕ) (pos : 0 < n) (bound : n ≤ p) : (n : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos bound).ne_zero
  dsimp only
  intro C
  exact six_common_exit_of_paid_scan (F 5) (F 6) (mono (by decide)) cap T x
    (advance 5).2.1 (advance 5).2.2 (fun j => h (j.val+1)) (h 0) (clock 0)
    (fun j => clock (j.val+1))
    (fun j => mono (by have := j.isLt; omega) (seed (j.val+1))) units (by omega) C

/-- The actual reflected scan feeds the same affine contradiction as
the forward scan. No inverse of an output weight is involved. -/
private theorem reflected_word_six_paid_caps_impossible {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (cap : finrank K (primitiveBack A b 6) ≤ finrank K (primitiveBack A b 5)+1)
    (small : finrank K (primitiveBack A b 5) ≤ finrank K (primitiveBack A b 3)+3 ∨
      finrank K (primitiveBack A b 5) ≤ finrank K (primitiveBack A b 4)+1) : False := by
  let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
  let F (j : ℕ) := (primitiveBack A b j).map ρ
  obtain ⟨C,singular⟩ := reflected_word_six_minor_of_dim_caps ha ho hp small
  obtain ⟨u,w,_,u0,clock,_,center,guard,unique⟩ :=
    reflected_word_six_common_exit ha ho hp cap C
  exact six_centered_scan_singular_minor_impossible
    (fun _ pos pay => (ho.hasQuadratureOrder.isUnit pos pay).ne_zero) (by omega)
    (fun j i => normalize (F 5) (ρ (reflectedStageWeight A b (j.val+1))) (C.label i))
    C.B (fun i => (ρ (reflectedClock A)) (C.label i)) u w
    C.independent C.weak u0 clock center guard unique singular

/-- At word order at least twelve, a one-dimensional reflected exit
from grade six forces four dimensions since grade four. The reflected
grade-six space has index five in `primitiveBack`. -/
theorem reflected_word_grade_six_gain_of_small_exit {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (cap : finrank K (primitiveBack A b 6) ≤ finrank K (primitiveBack A b 5)+1) :
    finrank K (primitiveBack A b 3)+4 ≤ finrank K (primitiveBack A b 5) := by
  by_contra z
  exact reflected_word_six_paid_caps_impossible ha ho hp cap (Or.inl (by omega))

/-- The small reflected exit also forces two new directions from
grade five to grade six. -/
theorem reflected_word_grade_six_adjacent_gain_of_small_exit {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 12 ≤ p)
    (cap : finrank K (primitiveBack A b 6) ≤ finrank K (primitiveBack A b 5)+1) :
    finrank K (primitiveBack A b 4)+2 ≤ finrank K (primitiveBack A b 5) := by
  by_contra z
  exact reflected_word_six_paid_caps_impossible ha ho hp cap (Or.inr (by omega))

end RKResearch.Certified.Graded.Chronological
