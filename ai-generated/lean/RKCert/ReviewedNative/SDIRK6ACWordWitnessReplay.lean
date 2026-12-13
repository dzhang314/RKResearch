module

public import RKCert.ReviewedNative.SDIRK6ACWordWitnessData
public import RKCert.ReviewedNative.CubicQuadraticQuadraticReplay
public import RKCert.ReviewedNative.FiniteScaledOrderCheck

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! Replay integer numerator identities in the six-coordinate tower and
specialize them to an actual tableau. The real root proof is separate. -/
namespace RKResearch.Certified.SDIRK6ACWordWitness

open RKResearch FiniteRootedTree CubicQuadraticQuadraticReplay
open CubicCubicQuadraticReplay (val3 v3 v2)
open scoped BigOperators FiniteRootedTree Matrix

private abbrev Vec := Fin 6 → C6

private def rawDiag : C6 := sc6 (Int.ofNat aUnit) ((72, -18, 1), (0, 0, 0))

private def rawA (i j : Fin 6) : C6 :=
  if i = j then rawDiag
  else if j < i then (strictLowerData.getD i.val []).getD j.val (pack6 0)
  else pack6 0

private theorem rawA_diag (i : Fin 6) : rawA i i = rawDiag := by
  simp [rawA]

private theorem rawA_above {i j : Fin 6} (h : i < j) : rawA i j = pack6 0 := by
  simp [rawA, ne_of_lt h, not_lt.mpr h.le]

private def rawB (i : Fin 6) : C6 := weightData.getD i.val (pack6 0)

private def csum : {n : ℕ} → (Fin n → C6) → C6
  | 0, _ => pack6 0
  | n+1, f => add6 (f 0) (csum (fun j : Fin n => f j.succ))

private def rawOne : Vec := fun _ => pack6 1
private def act (v : Vec) : Vec := fun i => csum (fun j => mul6 red (rawA i j) (v j))
private def rawClock : Vec := act rawOne
private def pointwise (u v : Vec) : Vec := fun i => mul6 red (u i) (v i)
private def out (v : Vec) : C6 := csum (fun i => mul6 red (rawB i) (v i))

/-- The outer operation is listed first; the tail acts first on the constant.
False is the tableau operation, true the diagonal clock operation. -/
@[expose] def wordTree : List Bool → FiniteRootedTree
  | [] => .leaf
  | false :: w => .leaf ◂ wordTree w
  | true :: w => wordTree w ◂ .leaf

theorem wordTree_order (w : List Bool) : ((wordTree w).order : ℕ) = w.length+1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [wordTree, order, PNat.add_coe, PNat.one_coe, ih,
      List.length_cons]
    omega

private def rawWord : List Bool → Vec
  | [] => rawOne
  | false :: w => act (rawWord w)
  | true :: w => pointwise (rawWord w) rawClock

private def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [false :: w, true :: w]

private theorem word_mem (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    change a :: w ∈ (words w.length).flatMap (fun v => [false :: v, true :: v])
    exact List.mem_flatMap.mpr ⟨w, ih, by cases a <;> simp⟩

def checkWord (w : List Bool) : Bool :=
  decide (sc6 (Int.ofNat ((wordTree w).factorial : ℕ)) (out (rawWord w)) =
    pack6 (Int.ofNat (bDen*aDen^w.length)))

def checkWords : Bool := (List.range 6).all fun n => (words n).all checkWord

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem checkedWords : checkWords = true := by decide +kernel

private theorem checkedWord (w : List Bool) (hw : w.length ≤ 5) : checkWord w = true := by
  have hl : w.length ∈ List.range 6 := List.mem_range.mpr (by omega)
  exact List.all_eq_true.mp (List.all_eq_true.mp checkedWords w.length hl) w (word_mem w)

private def twig : FiniteRootedTree := .leaf ◂ .leaf
def fork5 : FiniteRootedTree := (.leaf ◂ twig) ◂ twig

private theorem fork5_grade : ((fork5.order : ℕ) - 1) = 4 := by decide +kernel
private theorem fork5_factorial : (fork5.factorial : ℕ) = 20 := by decide +kernel

private def rawForkVec : Vec := pointwise (act rawClock) (act rawClock)
private def rawForkGap : C6 :=
  add6 (sc6 20 (out rawForkVec)) (pack6 (-Int.ofNat (bDen*aDen^4)))

def checkFork : Bool :=
  decide (mul6 red rawForkGap rawInv = pack6 (Int.ofNat (20*bDen*aDen^4*invDen)))

set_option maxRecDepth 60000 in
theorem checkedFork : checkFork = true := by decide +kernel

section Soundness

variable {K : Type*} [Field K] [CharZero K] {z y : K}

structure RootPair (z y : K) : Prop where
  inner : z^3 = val3 z red.inner
  middle : y^2 = val6 z y red.middle

private def ev (z y : K) (v : Vec) : Fin 6 → K := fun i => val6 z y (v i)
private def matNum (z y : K) : Matrix (Fin 6) (Fin 6) K :=
  fun i j => val6 z y (rawA i j)
private def weightNum (z y : K) : Fin 6 → K := ev z y rawB

def A (z y : K) : Matrix (Fin 6) (Fin 6) K := (aDen:K)⁻¹ • matNum z y
def b (z y : K) : Fin 6 → K := (bDen:K)⁻¹ • weightNum z y

private theorem aDen_ne : (aDen:K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)
private theorem bDen_ne : (bDen:K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide +kernel)

private theorem scaleA : matNum z y = (aDen:K) • A z y := by
  rw [A, smul_smul, mul_inv_cancel₀ (aDen_ne (K:=K)), one_smul]

private theorem scaleB : weightNum z y = (bDen:K) • b z y := by
  rw [b, smul_smul, mul_inv_cancel₀ (bDen_ne (K:=K)), one_smul]

set_option linter.unusedSectionVars false in
theorem lowerTriangular (z y : K) : (A z y).IsLowerTriangular := by
  intro i j hij
  change (aDen:K)⁻¹ * val6 z y (rawA i j) = 0
  rw [rawA_above (show i < j from hij), val6_pack, Int.cast_zero, mul_zero]

theorem common_diagonal (h : RootPair z y) (hn : z ≠ 0) (i : Fin 6) :
    A z y i i = z⁻¹ := by
  have hz := h.inner
  norm_num [red, val3, v3] at hz
  have hp : ((72:K) - 18*z + z^2)*z = 48 := by linear_combination hz
  have hh : val6 z y ((72, -18, 1), (0, 0, 0)) = 72-18*z+z^2 := by
    norm_num [val6, v2, val3, v3]
    ring
  have hv : val6 z y (rawA i i)*z = (aDen:K) := by
    rw [rawA_diag, rawDiag, val6_sc, Int.ofNat_eq_natCast, Int.cast_natCast, hh, mul_assoc, hp]
    simp only [aDen, Nat.cast_mul, Nat.cast_ofNat]
    ring
  apply mul_right_cancel₀ hn
  change ((aDen:K)⁻¹ * val6 z y (rawA i i))*z = z⁻¹*z
  rw [mul_assoc, hv, inv_mul_cancel₀ (aDen_ne (K:=K)), inv_mul_cancel₀ hn]

omit [CharZero K] in
private theorem val_sum {n : ℕ} (f : Fin n → C6) :
    val6 z y (csum f) = ∑ i, val6 z y (f i) := by
  induction n with
  | zero => simp [csum]
  | succ n ih => simp only [csum, val6_add, ih, Fin.sum_univ_succ]

omit [CharZero K] in
private theorem ev_one : ev z y rawOne = 1 := by
  ext i
  simp [ev, rawOne]

omit [CharZero K] in
private theorem ev_act (h : RootPair z y) (v : Vec) :
    ev z y (act v) = matNum z y *ᵥ ev z y v := by
  ext i
  simp only [ev, act, matNum, val_sum, val6_mul h.inner h.middle, Matrix.mulVec_apply_eq_sum]

omit [CharZero K] in
private theorem ev_pointwise (h : RootPair z y) (v w : Vec) :
    ev z y (pointwise v w) = ev z y v * ev z y w := by
  ext i
  simp only [ev, pointwise, val6_mul h.inner h.middle, Pi.mul_apply]

omit [CharZero K] in
private theorem ev_out (h : RootPair z y) (v : Vec) :
    val6 z y (out v) = weightNum z y ⬝ᵥ ev z y v := by
  simp only [out, val_sum, val6_mul h.inner h.middle, weightNum, ev, dotProduct]

omit [CharZero K] in
private theorem ev_word (h : RootPair z y) (w : List Bool) :
    ev z y (rawWord w) = Φ (wordTree w) (matNum z y) := by
  induction w with
  | nil => simpa only [rawWord, wordTree, Φ] using ev_one (z:=z) (y:=y)
  | cons a w ih =>
    cases a <;> simp only [rawWord, wordTree, Φ, ev_act h, ev_pointwise h, rawClock,
      ev_one, ih, one_mul]

omit [CharZero K] in
private theorem ev_fork (h : RootPair z y) :
    ev z y rawForkVec = Φ fork5 (matNum z y) := by
  simp only [rawForkVec, ev_pointwise h, rawClock, ev_act h, ev_one, fork5, twig, Φ, one_mul]

omit [CharZero K] in
private theorem intOfNat_cast (n : ℕ) : (↑(Int.ofNat n) : K) = (n : K) :=
  (congrArg (fun j : ℤ => (j : K)) (Int.ofNat_eq_natCast n)).trans (Int.cast_natCast n)

private theorem paid_scale (t : FiniteRootedTree) :
    ((t.factorial : ℕ):K) * (weightNum z y ⬝ᵥ Φ t (matNum z y)) =
      ((bDen:K)*(aDen:K)^((t.order:ℕ)-1)) *
        (((t.factorial:ℕ):K)*(b z y ⬝ᵥ Φ t (A z y))) := by
  rw [scaleA, scaleB, Φ_matrix_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem word_weight (h : RootPair z y) (w : List Bool) (hw : w.length ≤ 5) :
    (((wordTree w).factorial:ℕ):K) * (b z y ⬝ᵥ Φ (wordTree w) (A z y)) = 1 := by
  have hc : sc6 (Int.ofNat ((wordTree w).factorial:ℕ)) (out (rawWord w)) =
      pack6 (Int.ofNat (bDen*aDen^w.length)) :=
    of_decide_eq_true (by simpa only [checkWord] using checkedWord w hw)
  have hv := congrArg (val6 z y) hc
  have hn : ((wordTree w).order:ℕ)-1 = w.length := by rw [wordTree_order]; omega
  simp only [val6_sc, val6_pack, ev_out h, ev_word h] at hv
  rw [intOfNat_cast ((wordTree w).factorial : ℕ), intOfNat_cast (bDen*aDen^w.length)] at hv
  rw [paid_scale, hn, Nat.cast_mul, Nat.cast_pow] at hv
  exact (mul_left_cancel₀
    (mul_ne_zero (bDen_ne (K:=K)) (pow_ne_zero _ (aDen_ne (K:=K)))))
    (hv.trans (mul_one _).symm)

theorem fork_condition_fails (h : RootPair z y) :
    (20:K) * (b z y ⬝ᵥ Φ fork5 (A z y)) ≠ 1 := by
  intro he
  have hp := paid_scale (z:=z) (y:=y) fork5
  simp only [fork5_grade, fork5_factorial, Nat.cast_ofNat, he, mul_one] at hp
  have hz : val6 z y rawForkGap = 0 := by
    simp only [rawForkGap, val6_add, val6_sc, val6_pack, Int.cast_neg,
      Int.cast_ofNat, ev_out h, ev_fork h]
    rw [intOfNat_cast (bDen*aDen^4), Nat.cast_mul, Nat.cast_pow]
    linear_combination hp
  have hc : mul6 red rawForkGap rawInv =
      pack6 (Int.ofNat (20*bDen*aDen^4*invDen)) :=
    of_decide_eq_true (by simpa only [checkFork] using checkedFork)
  have hv := congrArg (val6 z y) hc
  simp only [val6_mul h.inner h.middle, hz, zero_mul, val6_pack, Int.ofNat_eq_natCast, Int.cast_natCast] at hv
  have hn : ((20*bDen*aDen^4*invDen : ℕ):K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by decide +kernel)
  exact hn hv.symm

theorem not_order_five (h : RootPair z y) : ¬ HasOrder 5 (A z y) (b z y) := by
  intro ord
  apply fork_condition_fails h
  have hh := ord fork5 (by decide +kernel)
  change (((fork5.factorial:ℕ):K)) * (b z y ⬝ᵥ Φ fork5 (A z y)) = 1 at hh
  simpa only [fork5_factorial, Nat.cast_ofNat] using hh

end Soundness
end RKResearch.Certified.SDIRK6ACWordWitness
