module

public import RKCert.ReviewedNative.GradedPrefix
public import RKCert.ReviewedNative.GradedSeparation
public import RKCert.ReviewedNative.ReflectedMoments
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Native order-eleven paid prefix decoder

The first ten actual coordinates cannot carry all five positive taps
on the whole degree-five rooted space. This works on the reviewed
`HasOrder`, not a list of scalar clock tests standing in for it.
-/
namespace RKResearch.Certified.Graded.ERK11PaidPrefix
open RKResearch FiniteRootedTree Module
open scoped Classical Matrix FiniteRootedTree
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

section Taps
variable {ι : Type*} [Fintype ι] {A : Matrix ι ι K} {b : ι → K} {p : ℕ}

/-- Actual `b A^m` output, as a linear form on the real stage vector. -/
abbrev tap (A : Matrix ι ι K) (b : ι → K) (m : ℕ) : (ι → K) →ₗ[K] K :=
  (row b).comp (mat A ^ m)

theorem tap_succ (m : ℕ) (v : ι → K) :
    tap A b (m+1) v = tap A b m (mat A v) := by
  simp only [tap, LinearMap.comp_apply, pow_succ]
  rfl

/-- The exact normalized unary-path moment, with its rooted grade paid. -/
theorem tap_normTree (ho : HasOrder p A b) (m : ℕ) (t : FiniteRootedTree)
    (pay : m + (t.order : ℕ) ≤ p) :
    tap A b m (normTree A t) =
      (((t.order : ℕ)-1).factorial : K) / ((m+(t.order : ℕ)).factorial : K) := by
  have nt : (t.order : ℕ) ≠ 0 := t.order.ne_zero
  have nz : ((t.order : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr nt
  induction m generalizing t with
  | zero =>
    have e := probe_normTree ho t 0 (by omega)
    have ep : probe A b 0 (normTree A t) = tap A b 0 (normTree A t) := by
      simp only [probe, pow_zero, mul_one, tap, LinearMap.comp_apply]
      rfl
    rw [ep] at e
    simp only [Nat.zero_add] at e ⊢
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
    rw [← Nat.mul_factorial_pred nt, Nat.cast_mul]
    rw [←mul_assoc, mul_comm (tap A b 0 (normTree A t)), e, one_mul]
  | succ m ih =>
    let u := (.leaf ◂ t)
    have eo : ((u.order : ℕ)) = (t.order : ℕ)+1 := by
      simp only [u, order, PNat.add_coe, PNat.one_coe]; omega
    have z := ih u (by omega) u.order.ne_zero (Nat.cast_ne_zero.mpr u.order.ne_zero)
    have z' : ((t.order : ℕ) : K) * tap A b (m+1) (normTree A t) =
        ((t.order : ℕ).factorial : K) / ((m+1+(t.order : ℕ)).factorial : K) := by
      have eo' : (u.order : ℕ)-1 = (t.order : ℕ) := by omega
      have em' : m+(u.order : ℕ) = m+1+(t.order : ℕ) := by omega
      rw [eo',em'] at z
      change tap A b m (normTree A (.leaf ◂ t)) = _ at z
      rwa [normTree_unary, map_smul, smul_eq_mul, ←tap_succ] at z
    have rhs : ((t.order : ℕ):K) *
        ((((t.order : ℕ)-1).factorial : K) / ((m+1+(t.order : ℕ)).factorial : K)) =
        ((t.order : ℕ).factorial : K) / ((m+1+(t.order : ℕ)).factorial : K) := by
      rw [← mul_div_assoc, ← Nat.cast_mul, Nat.mul_factorial_pred nt]
    exact mul_left_cancel₀ nz (z'.trans rhs.symm)

/-- Every genuine homogeneous defect has zero paid unary tap. -/
theorem tap_zeroSpace (ho : HasOrder p A b) {m j : ℕ} (pay : m+j+1≤p) :
    zeroSpace A j ≤ (tap A b m).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,u,e,ht,rfl⟩
  change tap A b m (normTree A t-normTree A u) = 0
  rw [map_sub, tap_normTree ho m t (by omega), tap_normTree ho m u (by rw [←e]; omega), e, sub_self]

private theorem tap_coeffEval (ho : HasOrder p A b) {m q : ℕ} (pay : m+q+1≤p)
    (a : Fin (q+1) → K) :
    tap A b m (coeffEval A q a) =
      ∑ j : Fin (q+1), a j * ((j.val.factorial : K) / ((m + j.val + 1).factorial : K)) := by
  rw [coeffEval_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, tap_normTree ho m _ (by rw [order_clockTree]; have := j.isLt; omega),
    order_clockTree, Nat.add_sub_cancel, ←Nat.add_assoc]

/-- Equality of the paid unary tap and the scaled reflected-clock row,
proved on the real native rooted span. -/
theorem reflectedProbe_factorial_tap (ho : HasOrder p A b) (k j : ℕ) (v : ι → K)
    (hv : v∈treeSpace A j) (pay : k+j+1≤p) :
    reflectedProbe A b 0 k v=(k.factorial:K)*tap A b k v := by
  induction k generalizing j v with
  | zero => simp [tap, reflectedProbe]
  | succ k ih =>
    have e := reflectedStageRow_treeSpace ho j k (by omega) hv
    change row (reflectedStageRow A b k) v=0 at e
    rw [reflectedStageRow_pair,sub_eq_zero] at e
    have a := ih (j+1) (mat A v) (mat_treeSpace A j hv) (by omega)
    rw [←e,a,←tap_succ,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

/-- The actual single-clock word, at its precise rooted grade.
Taking `v=A^i w` gives the cost `k+i+1`. -/
theorem tap_one_reflected_clock (ho : HasOrder p A b) {k j : ℕ} (v : ι → K)
    (hv : v∈treeSpace A j) (pay : k+j+2≤p) :
    tap A b k (diag (reflectedClock A) v)=((k+1:ℕ):K)*tap A b (k+1) v := by
  have d : diag (reflectedClock A) v = v-diag (nodes A) v := by
    ext i
    simp [reflectedClock,sub_mul]
  have e : diag (reflectedClock A) v∈treeSpace A (j+1) := by
    rw [d]
    exact (treeSpace A (j+1)).sub_mem (treeSpace_mono A (by omega) hv) (diag_treeSpace A j hv)
  have a := reflectedProbe_factorial_tap ho k (j+1) (diag (reflectedClock A) v) e (by omega)
  have b0 := reflectedProbe_factorial_tap ho (k+1) j v hv (by omega)
  have r : reflectedProbe A b 0 k (diag (reflectedClock A) v)=reflectedProbe A b 0 (k+1) v := by
    simp only [reflectedProbe,row_apply,dotProduct,diag_apply,pow_succ]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl
  rw [r,b0,Nat.factorial_succ,Nat.cast_mul] at a
  have z : (k.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ z
  rw [←a]
  ac_rfl

end Taps

def betaFive (K : Type*) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  fun i j => (((j.val+1).factorial : ℕ) : K) / (((i.val+j.val+3).factorial : ℕ) : K)

private def betaInverse (K : Type*) [Field K] : Matrix (Fin 5) (Fin 5) K := fun i j =>
  (( ![![210, -6720, 90720, -604800, 1663200],
      ![-3360, 104160, -1360800, 8769600, -23284800],
      ![15120, -453600, 5745600, -35985600, 93139200],
      ![-25200, 730800, -8996400, 55036800, -139708800],
      ![13860, -388080, 4656960, -27941760, 69854400]] : Fin 5 → Fin 5 → ℤ) i j : K)

set_option maxHeartbeats 3000000 in
private theorem betaInverse_mul (K : Type*) [Field K] [CharZero K] :
    betaInverse K * betaFive K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [betaFive, betaInverse, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
      Nat.factorial_succ]

theorem betaFive_kernel (a : Fin 5 → K)
    (h : ∀ i : Fin 5, ∑ j : Fin 5, a j * (betaFive K i j) = 0) : a = 0 := by
  have z : betaFive K *ᵥ a = 0 := by
    ext i
    simpa only [Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using h i
  have e := congrArg (fun v : Fin 5 → K => betaInverse K *ᵥ v) z
  simpa only [Matrix.mulVec_mulVec, betaInverse_mul, Matrix.one_mulVec, Matrix.mulVec_zero] using e

private theorem coeffEval_prefix {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
    (ha : ∀ i j, i ≤ j → A i j = 0) (hk : 10≤s) (a : Fin 6 → K) :
    prefixRestrict hk (coeffEval A 5 a) = coeffEval (prefixMatrix A hk) 5 a := by
  simp only [coeffEval_apply, map_sum, map_smul, normTree_prefix ha hk]

/-- The actual grades and the literal first ten rows in the autonomous
change from factored positive taps to a separating dense decoder. -/
theorem prefixSeparated_of_all_taps_kill_late {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (ha : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder 11 A b) (hk : 10≤s)
    (kill : ∀ v ∈ treeSpace A 5, prefixRestrict hk v = 0 →
      ∀ m : Fin 5, tap A b (m.val+1) v = 0) :
    ∀ a, coeffEval (prefixMatrix A hk) 5 a ∈ zeroSpace (prefixMatrix A hk) 5 → a = 0 := by
  intro a ev
  have z : a 0 = 0 := by
    have z := origin_zeroSpace (prefix_strict_lower ha hk) 5 ev
    exact (coeffEval_origin (prefix_strict_lower ha hk) 5 a).symm.trans z
  rw [←zeroSpace_prefix ha hk 5] at ev
  obtain ⟨d,hd,ed⟩ := ev
  let v := coeffEval A 5 a-d
  have vm : v ∈ treeSpace A 5 := (treeSpace A 5).sub_mem (coeffEval_mem_treeSpace A 5 a)
    (zeroSpace_le_treeSpace A 5 hd)
  have pv : prefixRestrict hk v = 0 := by
    change prefixRestrict hk (coeffEval A 5 a-d) = 0
    rw [map_sub,coeffEval_prefix ha hk,ed,sub_self]
  have h (m : Fin 5) :
      ∑ j : Fin 5, a j.succ * betaFive K m j = 0 := by
    have p : m.val+1+5+1≤11 := by have :=m.isLt; omega
    have e := kill v vm pv m
    change tap A b (m.val+1) (coeffEval A 5 a-d) = 0 at e
    rw [map_sub, tap_zeroSpace ho (m:=m.val+1) (j:=5) p hd, sub_zero,
      tap_coeffEval ho (m:=m.val+1) (q:=5) p, Fin.sum_univ_succ, z, zero_mul, zero_add] at e
    simpa only [betaFive, Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using e
  ext i
  exact Fin.cases z (fun j => congrFun (betaFive_kernel (fun j => a j.succ) h) j) i

end
end RKResearch.Certified.Graded.ERK11PaidPrefix
