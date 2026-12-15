module

public import RKCert.ReviewedNative.Chronological.DIRKReflectedSixScan
public import RKCert.ReviewedNative.Chronological.DIRKWordSixIndependentBranch

import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open RKResearch Reverse Module
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

/-- One normalized seven-input scan with a common exit pays both
affine cases. There is no six-input minor assumption. -/
private theorem seven_centered_chart_impossible {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 8 ≤ p)
    (P : Fin 8 → Fin 7 → K) (B : Fin 7 → Fin 7 → K) (x u w : Fin 7 → K)
    (ind : LinearIndependent K (fun i (j : Fin 7) => P j.castSucc i))
    (lower : ∀ i j, i < j → B i j = 0) (u0 : u 0 = 1)
    (clock : ∀ i (j : Fin 7), P j.succ i = x i*P j.castSucc i+u i*w j)
    (cent : ∀ i (j : Fin 7), ((j.val+2 : ℕ) : K)*
      ((∑ l, B i l*P j.castSucc l)-u i*B 0 0*P j.castSucc 0) =
      x i*P j.castSucc i-x 0*u i*P j.castSucc 0)
    (guard : ∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0)
    (unique : ∀ i j, x i = 0 → x j = 0 → i = j) : False := by
  let r (i j : Fin 7) := P j.castSucc i
  have clock₆ (i : Fin 7) (j : Fin 6) :
      r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc) := by
    have h₀ : r 0 j.succ = x 0*r 0 j.castSucc+u 0*w j.castSucc := clock 0 j.castSucc
    have hᵢ : r i j.succ = x i*r i j.castSucc+u i*w j.castSucc := clock i j.castSucc
    rw [u0,one_mul] at h₀
    rw [hᵢ,h₀]
    ring
  obtain ⟨affine,noThree,nondep⟩ :=
    seven_centered_affine_opening units hp r B x u ind lower clock₆ cent guard unique
  exact seven_centered_independent_affine_impossible units hp r B x u
    ind lower clock₆ cent guard unique affine noThree nondep

/-- Transport either native clock/primitive orientation into the same
chart. Six links connect the seven independent inputs; the eighth
column is only an output. -/
private theorem seven_paid_scan_exit_impossible {s p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 8 ≤ p)
    (U V : Submodule K (Stages K (s+1))) (inc : U ≤ V)
    (cap : finrank K V ≤ finrank K U+1)
    (T : Stages K (s+1) →ₗ[K] Stages K (s+1)) (x : Stages K (s+1))
    (clT : U ≤ V.comap T) (clX : U ≤ V.comap (diag x))
    (f : ℕ → Stages K (s+1)) (clock : ∀ j, f (j+1) = x*f j)
    (paid : ∀ j : Fin 7, ((j.val+2 : ℕ) : K) • T (f (j.val+1))-f (j.val+2) ∈ V)
    (C : WeakRowCompression (d:=6)
      (fun j => normalize U (f (j.val+1))) ((normalize U).comp T)) : False := by
  let P (j : Fin 8) (i : Fin 7) := normalize U (f (j.val+1)) (C.label i)
  obtain ⟨u,w,_,u0,clk,_,center,guard,unique⟩ := common_exit_of_paid_scan (m:=5) U V inc cap
    T x clT clX (fun j => f (j.val+1)) (f 0) (clock 0) (fun j => clock (j.val+1)) paid units hp C
  exact seven_centered_chart_impossible units hp P C.B (fun i => x (C.label i)) u w
    C.independent C.weak u0 clk center guard unique

private theorem forward_word_rank_double_gain_of_seven_inputs {s p g : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b)
    (grade : 7 ≤ g) (pay : g+7 ≤ p) :
    finrank K (acWordZeroSpace A g)+2 ≤ finrank K (acWordZeroSpace A (g+1)) := by
  by_contra z
  have cap : finrank K (acWordZeroSpace A (g+1)) ≤ finrank K (acWordZeroSpace A g)+1 := by omega
  obtain ⟨C⟩ := forward_word_positive_scan (q:=6) (g:=g) ha ho (by omega) pay
  exact seven_paid_scan_exit_impossible (fun _ pos hi => (ho.hasQuadratureOrder.isUnit pos hi).ne_zero)
    (by omega) (acWordZeroSpace A g) (acWordZeroSpace A (g+1)) (acWordZeroSpace_mono A (by omega)) cap
    (mat A) (nodes A) (mat_acWordZeroSpace ho g (by omega)) (diag_acWordZeroSpace A g)
    (fun j => nodes A ^ j) (fun j => pow_succ' _ _) (fun j =>
      acWordZeroSpace_mono A (by have := j.isLt; omega) (monomialStageDefect_mem_acWordZeroSpace A (j.val+1))) C

private theorem reflected_word_rank_double_gain_of_seven_inputs {s p n : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b)
    (grade : 6 ≤ n) (pay : n+8 ≤ p) :
    finrank K (primitiveBack A b n)+2 ≤ finrank K (primitiveBack A b (n+1)) := by
  by_contra z
  let ρ := LinearMap.funLeft K K (Fin.rev : Fin (s+1) → Fin (s+1))
  let F (j : ℕ) := (primitiveBack A b j).map ρ
  let T := ρ.comp ((mat A.transpose).comp ρ)
  let x := ρ (reflectedClock A)
  let f (j : ℕ) := ρ (reflectedStageWeight A b j)
  obtain ⟨rank₀,advance,clock,seed,_,⟨C⟩⟩ :=
    reflected_word_scan_and_transport (q:=6) (g:=n) ha ho (by omega) (by omega)
  have rank (j : ℕ) : finrank K (F j) = finrank K (primitiveBack A b j) := rank₀ j
  have cap : finrank K (F (n+1)) ≤ finrank K (F n)+1 := by
    rw [rank (n+1), rank n]
    omega
  have mono : Monotone F := monotone_nat_of_le_succ (fun j => (advance j).1)
  exact seven_paid_scan_exit_impossible (fun _ pos hi => (ho.hasQuadratureOrder.isUnit pos hi).ne_zero)
    (by omega) (F n) (F (n+1)) (advance n).1 cap T x (advance n).2.1 (advance n).2.2 f clock
    (fun j => mono (by have := j.isLt; omega) (seed (j.val+1))) C

/-- The seven-input word bank forces a gain of two from physical
grade n+1 whenever n≥6 and n+8≤p, in both orientations. In the
reflected flag the same grade has primitiveBack index n. -/
theorem word_rank_double_gain_of_seven_inputs {s p n : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b)
    (grade : 6 ≤ n) (pay : n+8 ≤ p) :
    finrank K (acWordZeroSpace A (n+1))+2 ≤ finrank K (acWordZeroSpace A (n+2)) ∧
    finrank K (primitiveBack A b n)+2 ≤ finrank K (primitiveBack A b (n+1)) :=
  ⟨forward_word_rank_double_gain_of_seven_inputs ha ho (by omega) (by omega),
   reflected_word_rank_double_gain_of_seven_inputs ha ho grade pay⟩

end RKResearch.Certified.Graded.Chronological
