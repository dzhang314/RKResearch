module

public import RKCert.ReviewedNative.FiniteScaledOrderCheck
public import RKResearch.ERK

import Mathlib.Tactic.Ring

@[expose] public section

/-! # Seven explicit stages of exact order six over factorial-admissible rings

The literal tableau is the endpoint-duplicate construction in
`research/erk-six-ring-minimum`. The common denominator 960 divides (6!)².
The finite checker uses only integers. Specialization assumes neither a
field nor that 7 is a unit. -/

namespace RKResearch.Certified.ERK6FactorialSeven

open FiniteRootedTree
open scoped Matrix

def D : ℤ := 960

def rows : Array (Array ℤ) := #[
  #[], #[320], #[0, 640], #[80, 320, -80],
  #[1680, -8640, 2160, 5760],
  #[-45, 1080, -135, -405, -15],
  #[-15600, 77760, 2160, -31680, -960, -30720]]

def nums : Array ℤ := #[88, 0, 648, 648, 80, -512, 8]

def AInt : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun i j => if j < i then (rows[i.val]!)[j.val]! else 0

def bInt (i : Fin 7) : ℤ := nums[i.val]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checked :
    checkScaledOrder (fun v => AInt *ᵥ v) (fun v => bInt ⬝ᵥ v) D D 6 = true := by
  decide +kernel

def tallSeven : FiniteRootedTree := tallTree 7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem tallReceipt :
    (3 : ℤ) * ((tallSeven.factorial : ℤ) * (bInt ⬝ᵥ Φ tallSeven AInt) - D^7)
      = (-10) * D^7 := by decide +kernel

variable {R : Type*} [CommRing R]

def A (d : R) : Matrix (Fin 7) (Fin 7) R := d • AInt.map (Int.castRingHom R)
def b (d : R) : Fin 7 → R := d • (Int.castRingHom R ∘ bInt)

theorem explicit (d : R) : ERK (A d) := by
  intro i j hij
  change d * (((if j < i then (rows[i.val]!)[j.val]! else 0) : ℤ) : R) = 0
  simp [Fin.not_lt.mpr hij]

theorem order_six (d : R) (hd : (D : R) * d = 1) : HasOrder 6 (A d) (b d) := by
  let f := Int.castRingHom R
  have hf : f D * d = 1 := hd
  have hu : IsUnit (f D) := IsUnit.of_mul_eq_one d hf
  refine hasOrder_of_scaled_check (A := AInt) (b := bInt) (d := D) (e := D) f
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ hu hu checked
  · change AInt.map f = f D • (d • AInt.map f)
    rw [smul_smul, hf, one_smul]
  · change f ∘ bInt = f D • (d • (f ∘ bInt))
    rw [smul_smul, hf, one_smul]

def seventhDefect (d : R) : R :=
  (tallSeven.factorial : R) * (b d ⬝ᵥ Φ tallSeven (A d)) - 1

/-- The cleared tall-tree residual is −10/3, without dividing in the target. -/
theorem seventhDefect_three_mul (d : R) (hd : (D : R) * d = 1) :
    (3 : R) * seventhDefect d = -10 := by
  let f := Int.castRingHom R
  have hf : f D * d = 1 := hd
  have hp : (f D)^7 * d^7 = 1 := by rw [← mul_pow, hf, one_pow]
  have hmap := congrArg f tallReceipt
  simp only [map_mul, map_sub, map_pow, map_natCast, RingHom.map_dotProduct,
    RKResearch.map_Φ] at hmap
  have hgrade : (tallSeven.order : ℕ) - 1 = 6 := by decide
  simp only [seventhDefect, A, b, Φ_matrix_smul, hgrade, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have hneg : f (-10) = (-10 : R) := by simp [f]
  calc
    _ = f 3 * ((tallSeven.factorial : R) *
          ((f ∘ bInt) ⬝ᵥ Φ tallSeven (AInt.map f)) * d^7 - (f D)^7 * d^7) := by
      rw [hp]
      simp only [f, Int.coe_castRingHom, Int.cast_ofNat]
      ring
    _ = (f 3 * ((tallSeven.factorial : R) *
          ((f ∘ bInt) ⬝ᵥ Φ tallSeven (AInt.map f)) - (f D)^7)) * d^7 := by ring
    _ = f (-10) := by rw [hmap, mul_assoc, hp, mul_one]
    _ = -10 := hneg

/-- The first unpaid tall residual remains a unit on every paid specialization. -/
theorem seventhDefect_isUnit (d : R) (hd : (D : R) * d = 1) :
    IsUnit (seventhDefect d) := by
  refine IsUnit.of_mul_eq_one ((-288 : R) * d) ?_
  calc
    _ = (3 * seventhDefect d) * ((-96 : R) * d) := by ring
    _ = (960 : R) * d := by rw [seventhDefect_three_mul d hd]; ring
    _ = 1 := by simpa only [D, Int.cast_ofNat] using hd

theorem not_order_seven [Nontrivial R] (d : R) (hd : (D : R) * d = 1) :
    ¬ HasOrder 7 (A d) (b d) := by
  intro h
  have hu := seventhDefect_isUnit d hd
  unfold seventhDefect at hu
  rw [h tallSeven (by decide), sub_self] at hu
  exact not_isUnit_zero hu

theorem denom_unit (h : IsUnit (Nat.factorial 6 : R)) : IsUnit (D : R) := by
  have hpow : IsUnit (((Nat.factorial 6)^2 : ℕ) : R) := by
    simpa only [Nat.cast_pow] using h.pow 2
  have hD : (960 : ℕ) ∣ (Nat.factorial 6)^2 := by decide
  simpa only [D, Int.cast_ofNat, Nat.cast_ofNat] using
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (α := R) hD) hpow

theorem exists_exact_order_six [Nontrivial R] (h : IsUnit (Nat.factorial 6 : R)) :
    ∃ A' : Matrix (Fin 7) (Fin 7) R, ∃ b' : Fin 7 → R,
      ERK A' ∧ HasOrder 6 A' b' ∧ ¬ HasOrder 7 A' b' := by
  obtain ⟨d, hd⟩ := (denom_unit h).exists_right_inv
  exact ⟨A d, b d, explicit d, order_six d hd, not_order_seven d hd⟩

theorem exact_order_six_iff [Nontrivial R] :
    (∃ A' : Matrix (Fin 7) (Fin 7) R, ∃ b' : Fin 7 → R,
      ERK A' ∧ HasOrder 6 A' b' ∧ ¬ HasOrder 7 A' b') ↔
      IsUnit (Nat.factorial 6 : R) := by
  refine ⟨?_, exists_exact_order_six⟩
  rintro ⟨A', b', -, h, -⟩
  apply IsUnit.of_mul_eq_one (b' ⬝ᵥ Φ (tallTree 6) A')
  have he := h (tallTree 6) (by decide)
  have hf : ((tallTree 6).factorial : ℕ) = Nat.factorial 6 := by decide
  simpa only [hf] using he

end RKResearch.Certified.ERK6FactorialSeven

#print axioms RKResearch.Certified.ERK6FactorialSeven.order_six
#print axioms RKResearch.Certified.ERK6FactorialSeven.exact_order_six_iff
