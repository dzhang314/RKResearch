module

public import RKCert.ReviewedNative.SDIRK8ShiftedScalarTall
public import RKCert.ReviewedNative.SDIRK8ShiftedScalarSingleA
public import RKCert.ReviewedNative.SDIRK8ShiftedScalarSingleB
public import RKCert.ReviewedNative.SDIRK8ShiftedScalarPairA
public import RKCert.ReviewedNative.SDIRK8ShiftedScalarPairB
public import RKCert.ReviewedNative.SDIRK8ShiftedScalarPairC

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords
variable {K : Type*} [Field K] [CharZero K]

theorem scalar_one_formula (g : K) {r : ℕ} (hr : r≤6) (z : K) :
    241920*model (oneProg g r z) 1=8*(asix g r-6*z)*M g+(6-2*(r:K))*L g := by
  have pos : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases pos with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [Nat.cast_zero]
    exact mod_single0 g z
  · rw [Nat.cast_one]
    exact mod_single1 g z
  · rw [Nat.cast_ofNat]
    exact mod_single2 g z
  · rw [Nat.cast_ofNat]
    exact mod_single3 g z
  · rw [Nat.cast_ofNat]
    exact mod_single4 g z
  · rw [Nat.cast_ofNat]
    exact mod_single5 g z
  · rw [Nat.cast_ofNat]
    exact mod_single6 g z

theorem mod_one_cal (g : K) (hL : L g=0) {r : ℕ} (hr : r≤6) (z : K)
    (hz : model (oneProg g r z) 1=0) : z=alpha g r := by
  have h := scalar_one_formula g hr z
  have z3 : 8*(asix g r-6*z)*M g=0 := by simpa only [hz,hL,mul_zero,add_zero] using h.symm
  have z2 := (mul_eq_zero.mp z3).resolve_right (L_disjoint_M g hL)
  have z1 : asix g r-6*z=0 := (mul_eq_zero.mp z2).resolve_left (by norm_num)
  exact (eq_div_iff (by norm_num : (6:K)≠0)).2 ((mul_comm z 6).trans (sub_eq_zero.mp z1).symm)

private theorem pair_ne {x k u : K} (g : K) (hL : L g=0)
    (h : (40320*36)*x=k*P g+u*L g) (nz : k≠0) : x≠0 := by
  intro z
  exact mul_ne_zero nz (L_disjoint_P g hL) (by simpa only [z,hL,mul_zero,add_zero] using h.symm)

theorem mod_two_cal (g : K) (hL : L g=0) {r t : ℕ} (pos : 0<r) (lt : r<t) (up : t<6) :
    model (twoProg g r t (alpha g r) (alpha g t)) 1≠0 := by
  have somePair : (r=1 ∧ t=2) ∨ (r=1 ∧ t=3) ∨ (r=1 ∧ t=4) ∨ (r=1 ∧ t=5) ∨
      (r=2 ∧ t=3) ∨ (r=2 ∧ t=4) ∨ (r=2 ∧ t=5) ∨
      (r=3 ∧ t=4) ∨ (r=3 ∧ t=5) ∨ (r=4 ∧ t=5) := by omega
  rcases somePair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact pair_ne g hL (mod_pair12 g) (by norm_num)
  · exact pair_ne g hL (mod_pair13 g) (by norm_num)
  · exact pair_ne g hL (mod_pair14 g) (by norm_num)
  · exact pair_ne g hL (mod_pair15 g) (by norm_num)
  · exact pair_ne g hL (mod_pair23 g) (by norm_num)
  · exact pair_ne g hL (mod_pair24 g) (by norm_num)
  · exact pair_ne g hL (mod_pair25 g) (by norm_num)
  · exact pair_ne g hL (mod_pair34 g) (by norm_num)
  · exact pair_ne g hL (mod_pair35 g) (by norm_num)
  · exact pair_ne g hL (mod_pair45 g) (by norm_num)

end RKResearch.Certified.Graded.ShiftedWords
