module

public import RKCert.ReviewedNative.ERK6FactorialSeven

@[expose] public section

/-! # Three more stages for the literal seven-stage ERK6 head

Keep the physical rows of `ERK6FactorialSeven`, append three rows and replace
the output. The denominator divides (7!)³. This is the upper witness from
`research/erk-six-ring-minimum`, not a lower bound for unrestricted ERK7. -/

namespace RKResearch.Certified.ERK7FixedPrefixTen

open FiniteRootedTree
open scoped Matrix

def D : ℤ := 101606400

def suffixRows : Array (Array ℤ) := #[
    #[4888485, 14288400, 43877295, 57094065, -5073705, -89752320, 79380],
    #[-1472199120, 6515510400, 5404507920, 3935660400, -781487280, -11672317440,
      17781120, -1896652800],
    #[88200, -4233600, 57629880, -32969160, -2255960, -20979840, 525280, 87808000, -940800]]

def nums : Array ℤ :=
  #[6410880, 0, -9797760, -62052480, 4015872, 62760960, 459648, 70778880, -829440, 29859840]

def entry (i j : ℕ) : ℤ :=
  if i < 7 then 105840 * (ERK6FactorialSeven.rows[i]!)[j]!
  else (suffixRows[i-7]!)[j]!

def AInt : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j => if j < i then entry i.val j.val else 0

def bInt (i : Fin 10) : ℤ := nums[i.val]!

private theorem splitCheck {ts : List FiniteRootedTree} {ok : FiniteRootedTree → Bool} (n : ℕ)
    (h₁ : (ts.take n).all ok = true) (h₂ : (ts.drop n).all ok = true) : ts.all ok = true := by
  rw [← List.take_append_drop n ts, List.all_append, h₁, h₂]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem checked :
    checkScaledOrder (fun v => AInt *ᵥ v) (fun v => bInt ⬝ᵥ v) D D 7 = true := by
  unfold checkScaledOrder
  -- Limit peak kernel memory by splitting the 42 and 132 constructor trees.
  rw [List.range_succ, List.all_append, Bool.and_eq_true,
    List.range_succ, List.all_append, Bool.and_eq_true]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  refine ⟨⟨by decide +kernel, ?_⟩, ?_⟩
  · apply splitCheck 21 <;> decide +kernel
  · apply splitCheck 66 <;> apply splitCheck 33 <;> apply splitCheck 16 <;> decide +kernel

private theorem headReceipt : ∀ i j : Fin 7,
    AInt (i.castAdd 3) (j.castAdd 3) = 105840 * ERK6FactorialSeven.AInt i j := by
  decide +kernel

private theorem bushReceipt :
    (2268 : ℤ) * (((bushyTree 8).factorial : ℤ) * (bInt ⬝ᵥ Φ (bushyTree 8) AInt) - D^8)
      = -D^8 := by decide +kernel

variable {R : Type*} [CommRing R]

def A (d : R) : Matrix (Fin 10) (Fin 10) R := d • AInt.map (Int.castRingHom R)
def b (d : R) : Fin 10 → R := d • (Int.castRingHom R ∘ bInt)

theorem explicit (d : R) : ERK (A d) := by
  intro i j hij
  change d * (((if j < i then entry i.val j.val else 0) : ℤ) : R) = 0
  simp [Fin.not_lt.mpr hij]

theorem physical_prefix (d : R) :
    (A d).submatrix (Fin.castAdd 3) (Fin.castAdd 3) = ERK6FactorialSeven.A (d * 105840) := by
  ext i j
  change d * (AInt (i.castAdd 3) (j.castAdd 3) : R) =
    d * 105840 * (ERK6FactorialSeven.AInt i j : R)
  rw [headReceipt, Int.cast_mul, Int.cast_ofNat, mul_assoc]

theorem order_seven (d : R) (hd : (D : R) * d = 1) : HasOrder 7 (A d) (b d) := by
  have hu : IsUnit ((Int.castRingHom R) D) := IsUnit.of_mul_eq_one d hd
  refine hasOrder_of_scaled_check (A := AInt) (b := bInt) (d := D) (e := D) (Int.castRingHom R)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ hu hu checked <;>
    simp only [A, b, smul_smul, Int.coe_castRingHom, hd, one_smul]

/-- A unit defect at the order-eight bush, without division in the target. -/
theorem bush_defect (d : R) (hd : (D : R) * d = 1) :
    (2268 : R) * (((bushyTree 8).factorial : R) * (b d ⬝ᵥ Φ (bushyTree 8) (A d)) - 1)
      = -1 := by
  let f := Int.castRingHom R
  have hf : f D * d = 1 := hd
  have hp : (f D)^8 * d^8 = 1 := by rw [← mul_pow, hf, one_pow]
  have hm := congrArg (fun z => f z * d^8) bushReceipt
  simp only [map_mul, map_sub, map_neg, map_pow, map_natCast, RingHom.map_dotProduct,
    RKResearch.map_Φ, neg_mul, hp] at hm
  rw [mul_assoc _ _ (d^8), sub_mul, hp] at hm
  simp only [f, Int.coe_castRingHom, Int.cast_ofNat] at hm
  rw [← hm]
  have hg : ((bushyTree 8).order : ℕ) - 1 = 7 := by decide
  simp only [A, b, Φ_matrix_smul, hg, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Int.coe_castRingHom]
  rw [show d^8 = d^7 * d from pow_succ d 7]
  congr 2
  ac_rfl

theorem not_order_eight [Nontrivial R] (d : R) (hd : (D : R) * d = 1) :
    ¬ HasOrder 8 (A d) (b d) := by
  intro h
  have he := bush_defect d hd
  rw [h (bushyTree 8) (by decide), sub_self, mul_zero] at he
  exact neg_ne_zero.mpr one_ne_zero he.symm

theorem denom_unit (h : IsUnit (Nat.factorial 7 : R)) : IsUnit (D : R) := by
  have hpow : IsUnit (((Nat.factorial 7)^3 : ℕ) : R) := by
    simpa only [Nat.cast_pow] using h.pow 3
  have hD : (101606400 : ℕ) ∣ (Nat.factorial 7)^3 := by decide
  simpa only [D, Int.cast_ofNat, Nat.cast_ofNat] using
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (α := R) hD) hpow

theorem exact_extension_iff [Nontrivial R] :
    (∃ d₀ : R, (ERK6FactorialSeven.D : R) * d₀ = 1 ∧
      ∃ A' : Matrix (Fin 10) (Fin 10) R, ∃ b' : Fin 10 → R,
        A'.submatrix (Fin.castAdd 3) (Fin.castAdd 3) = ERK6FactorialSeven.A d₀ ∧
        ERK A' ∧ HasOrder 7 A' b' ∧ ¬ HasOrder 8 A' b') ↔ IsUnit (Nat.factorial 7 : R) := by
  constructor
  · rintro ⟨_, _, A', b', _, _, h, _⟩
    apply IsUnit.of_mul_eq_one (b' ⬝ᵥ Φ (tallTree 7) A')
    have hf : ((tallTree 7).factorial : ℕ) = Nat.factorial 7 := by decide
    simpa only [hf] using h (tallTree 7) (by decide)
  intro h
  obtain ⟨d, hd⟩ := (denom_unit h).exists_right_inv
  refine ⟨d * 105840, ?_, A d, b d, physical_prefix d, explicit d, order_seven d hd,
    not_order_eight d hd⟩
  have hs : ERK6FactorialSeven.D * 105840 = D := by decide
  rw [← hs, Int.cast_mul, Int.cast_ofNat, mul_assoc] at hd
  rwa [mul_comm d]

end RKResearch.Certified.ERK7FixedPrefixTen

#print axioms RKResearch.Certified.ERK7FixedPrefixTen.bush_defect
#print axioms RKResearch.Certified.ERK7FixedPrefixTen.exact_extension_iff
