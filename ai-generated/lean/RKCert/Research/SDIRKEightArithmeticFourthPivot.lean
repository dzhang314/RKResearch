module

public import Mathlib.Tactic.Ring.Basic

/-! Portable scalar gates for the actual paid arithmetic fourth read. -/

@[expose] public section
namespace RKCert.Research.SDIRKEightArithmeticFourthPivot

theorem arithmetic_repeat_gap_factor {R : Type*} [CommRing R] (u : R) :
    u^3 + 5*u^2 - u - 2 - 3*(-2+u+4*u^2-u^3) =
      (u-2)*(4*u^2+u-2) := by ring1

theorem repeated_clock_forces_primitive_coefficient {K : Type*} [Field K]
    (q g₁ g₄ j : K) (hj : q*g₁=j) (h₄ : (q-1)*g₄=j-g₁)
    (hneq : g₄≠g₁) : q=1 := by
  have hx : (q-1)*(g₄-g₁)=0 := by
    calc
      (q-1)*(g₄-g₁) = (q-1)*g₄-(q-1)*g₁ := by ring1
      _ = 0 := by rw [h₄,← hj]; ring1
  rcases mul_eq_zero.mp hx with h | h
  · exact sub_eq_zero.mp h
  · exact False.elim (hneq (sub_eq_zero.mp h))

theorem opposite_d_fourth_scale {R : Type*} [CommRing R]
    (L J zminus zplus K g q r T : R)
    (hK : 2*zminus*K=1) (hg : J*zplus*g=-(K*L))
    (ht : T=J*zminus*zplus) (hq : (q-1)*g=r) :
    -(L*(q-1)) = 2*T*r := by
  symm
  calc
    2*T*r = 2*zminus*(q-1)*(J*zplus*g) := by rw [ht,← hq]; ring1
    _ = -((2*zminus*K)*L*(q-1)) := by rw [hg]; ring1
    _ = -(L*(q-1)) := by rw [hK,one_mul]

theorem opposite_fourth_rank_geometry {R : Type*} [CommRing R] (u : R) :
    let k := 1+2*u-u^2
    let f := (u-2)*(4*u^2+u-2)
    let q := u^5-6*u^4+8*u^3+8*u^2-3*u-2
    (u*q+k*f=(u-1)*(u^5-9*u^4+14*u^3+16*u^2-6*u-4)) ∧
    (2*u*q+k*f=(u^3-4*u^2-u+2)*(2*u^3-8*u^2+u+2)) := by
  dsimp
  constructor <;> ring1

end RKCert.Research.SDIRKEightArithmeticFourthPivot
