module

public import RKCert.ReviewedNative.Chronological.WordRankBudget
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded

open RKResearch

/-- Keep even a negative last charge; the cut need not be optimal. -/
private theorem signedBudget {p e s : ℕ} (gap : e ≤ 1) (hp : 4 ≤ p)
    (budget : ∀ m, (p+1)/2 + 1 + wordRankCharge e m (p/2) +
      wordRankCharge e m ((p-1)/2) ≤ s) (m : ℕ) :
    (6*m+3)*p + 6 + 12*e*m^2 ≤ 6*s + 8*m^3 + 18*m^2 + 4*m := by
  have raw : 6*m*p + 12*e*m^2 ≤
      6*(wordRankCharge e m (p/2) + wordRankCharge e m ((p-1)/2)) +
        8*m^3 + 18*m^2 + 4*m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have bound : wordRankThreshold e (m+1) + 2*e*(m+1) ≤
          2*(m+1)^2 + (m+1) + e := by
        unfold wordRankThreshold
        split
        · rename_i h
          obtain ⟨rfl,hm⟩ := h
          rw [hm]
          decide
        · calc
            _ = 2*(m+1)*(m+1-e+e) + (m+1) + e := by ring
            _ = 2*(m+1)^2 + (m+1) + e := by
              rw [Nat.sub_add_cancel (show e ≤ m+1 by omega)]
              ring
            _ ≤ _ := le_rfl
      simp only [wordRankCharge, Finset.sum_Icc_succ_top (show 1 ≤ m+1 by omega)] at ih ⊢
      ring_nf at ih bound ⊢
      omega
  have := budget m
  rw [Nat.add_mul]
  omega

/-- The square cell starts at a half-integer in √p. -/
private theorem largeCoefficients {p e s : ℕ} (hp : 64 ≤ p)
    (paid : ∀ m : ℕ, (6*m+3)*p + 6 + 12*e*m^2 ≤ 6*s + 8*m^3 + 18*m^2 + 4*m) :
    529*p^3 < 5832*s^2 ∧ 16*p^3 < (12*s+3*p)^2 ∧ (e = 1 → p^3 < 9*s^2) := by
  have big : 16 ≤ Nat.sqrt (4*p) := Nat.le_sqrt'.mpr (by omega)
  let m := (Nat.sqrt (4*p)-1)/4
  have hm : 3 ≤ m := by unfold m; omega
  have lo : (4*m+1)^2 ≤ 4*p := Nat.le_sqrt'.mp (by unfold m; omega)
  have hi : 4*p < (4*m+5)^2 := Nat.sqrt_lt'.mp (by unfold m; omega)
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le lo
  let z := 2*(4*m+1)^3 + 3*(4*m+3)*r + 32
  have square : 256*p^3 < z^2 := by
    let q := 4*r^2 + (48*m^2+8*m+27)*r + 256*m^2+48
    have id : 4*(4*p)^3 + 8*(4*m+3)*q = z^2 + r*q := by
      rw [hr]
      unfold z q
      ring
    have limit : r < 8*(4*m+3) := by
      ring_nf at hr hi ⊢
      omega
    have := Nat.mul_lt_mul_of_pos_right limit (show 0 < q by unfold q; omega)
    rw [show 4*(4*p)^3 = 256*p^3 by ring] at id
    omega
  have pay : z + 96*e*m^2 + 28*m + 23 ≤ 48*s + 12*p := by
    have eq := congrArg (fun y : ℕ => 3*(4*m+3)*y) hr
    have raw := paid m
    unfold z
    ring_nf at eq raw ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · have base : (128*p)^2 ≤ 256*p^3 := by
      have h := Nat.mul_le_mul_right (p^2) hp
      ring_nf at h ⊢
      omega
    have lower : 128*p < z := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    have scale := Nat.pow_le_pow_left (show 29*z ≤ 1536*s by omega) 2
    ring_nf at scale
    omega
  · have cap := Nat.pow_le_pow_left (show z ≤ 48*s + 12*p by omega) 2
    ring_nf at cap ⊢
    omega
  · intro he
    subst e
    have cap : z ≤ 48*s := by
      have h := Nat.mul_le_mul_left m hm
      ring_nf at h hi pay
      omega
    have sq := Nat.pow_le_pow_left cap 2
    ring_nf at sq
    omega

private def shortFloor (e p : ℕ) : ℕ :=
  (p+1)/2 + if 4 ≤ p then 1 + (p+2*e-5) + (p+6*e-19) + (p+10*e-41) else 0

private theorem shortCheck : ∀ n : Fin 64, 0 < n.val →
    529*n.val^3 ≤ 5832*(shortFloor 0 n.val)^2 ∧
    16*n.val^3 < (12*shortFloor 0 n.val+3*n.val)^2 ∧
    16*n.val^3 < (12*shortFloor 1 n.val+3*n.val)^2 ∧
    n.val^3 < 9*(shortFloor 1 n.val)^2 := by
  decide +kernel

variable {R : Type*} [CommRing R] [Nontrivial R] {s p e : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

private theorem quadratureCap (h : HasACWordOrder p A b) : p ≤ 2*s := by
  by_contra! more
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  let E := coeffEval (A.map f) s
  let W := acWordZeroSpace (A.map f) s
  have dim := finrank_range_sup_eq_of_separation E W
    (coeff_separated_acWord_paid (h.map f) (q:=s) (j:=s) (by omega) (by omega))
  have cap := Submodule.finrank_le (E.range ⊔ W)
  rw [dim, Module.finrank_fin_fun] at cap
  omega

private theorem coefficients (h : HasACWordOrder p A b) (gap : e ≤ 1)
    (tri : ∀ i j, i.val < j.val + e → A i j = 0) (hp : 0 < p) :
    529*p^3 ≤ 5832*s^2 ∧ 16*p^3 < (12*s+3*p)^2 ∧ (e = 1 → p^3 < 9*s^2) := by
  have paid (h4 : 4 ≤ p) := signedBudget gap h4 (h.two_sided_stages gap tri h4)
  by_cases large : 64 ≤ p
  · obtain ⟨hw,he⟩ := largeCoefficients large (paid (by omega))
    exact ⟨hw.le,he⟩
  have small : shortFloor e p ≤ s := by
    unfold shortFloor
    split
    · rename_i h4
      have a := paid h4 0
      have b₁ := paid h4 1
      have c := paid h4 2
      have d := paid h4 3
      ring_nf at a b₁ c d
      omega
    · have := quadratureCap h
      omega
  obtain ⟨h0,h1,h2,h3⟩ := shortCheck ⟨p,by omega⟩ hp
  change 529*p^3 ≤ 5832*(shortFloor 0 p)^2 at h0
  change 16*p^3 < (12*shortFloor 0 p+3*p)^2 at h1
  change 16*p^3 < (12*shortFloor 1 p+3*p)^2 at h2
  change p^3 < 9*(shortFloor 1 p)^2 at h3
  have scaled := Nat.pow_le_pow_left
    (show 12*shortFloor e p+3*p ≤ 12*s+3*p by omega) 2
  have sq := Nat.pow_le_pow_left small 2
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> omega

/-- The best uniform coefficient certified by the two-sided DIRK word count.
The numerical count equals 23 at order 18; this is not a construction. -/
theorem HasACWordOrder.dirk_stage_coefficient (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hp : 0 < p) : 23^2*p^3 ≤ 18^3*s^2 :=
  (coefficients h (e:=0) (by decide) (fun _ _ lt => ha lt) hp).1

/-- A linear finite-order correction retains the leading coefficient one third. -/
theorem HasACWordOrder.dirk_stage_coefficient_corrected (h : HasACWordOrder p A b)
    (ha : A.IsLowerTriangular) (hp : 0 < p) : 16*p^3 < (12*s+3*p)^2 :=
  (coefficients h (e:=0) (by decide) (fun _ _ lt => ha lt) hp).2.1

/-- The explicit word count beats p^(3/2)/3 strictly at every positive order. -/
theorem HasACWordOrder.erk_stage_coefficient (h : HasACWordOrder p A b)
    (ha : ∀ i j, i ≤ j → A i j = 0) (hp : 0 < p) : p^3 < 9*s^2 :=
  (coefficients h (e:=1) le_rfl (fun i j lt => ha i j (Nat.le_of_lt_succ lt)) hp).2.2 rfl

end RKResearch.Certified.Graded
