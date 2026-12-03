module

public import RKCert.ReviewedNative.SDIRK8CentralSecantDistinctExit
public import RKCert.ReviewedNative.SDIRK8CentralSecantRepeatedExit
public import RKCert.ReviewedNative.SDIRK8CentralSecantAbsDropExit
public import RKCert.ReviewedNative.SDIRK8CentralSecantSqDropExit
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralSecant
open ThreeCoordinateKernel AffineCubicSecants CentralPower GradedPathHeight GradedPathHeight.Words ShiftedWords Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

theorem distinct_regular {g x y : K} (ng : g≠0) (nc : lh g 3≠0)
    (e : Secant (lh g 0) (lh g 1) (lh g 2) (lh g 3) (x+y) (x*y)) (H : System g x y) : False := by
  have r:=secThree_zero g (x+y) (x*y) ng nc e H.middle_three
  have t:=secTwo_zero g (x+y) (x*y) ng e H.middle_two
  have v:=push_sum _ _ _ _ _ _ e (secThree g)
  rw [r,mul_zero] at v
  have w:=push_product _ _ _ _ _ _ e (secThree g)
  rw [r,mul_zero] at w
  exact distinct_impossible g ng nc (minor_zero r t v) (minor_zero r t w)

theorem repeated_regular {g x : K} (ng : g≠0) (nc : lh g 3≠0)
    (hx : value3 (lh g 0) (lh g 1) (lh g 2) (lh g 3) x=0) (H : System g x x) : False := by
  have u:=H.middle_two
  have v:=H.middle_three
  rw [←two_mul] at u v
  have r:=onThree_zero g x ng nc hx v
  have t:=onTwo_zero g x ng hx u
  have p:=push_root _ _ _ _ _ hx (onThree g)
  have q:=push_root _ _ _ _ _ hx (onTwo g)
  rw [r,mul_zero] at p
  rw [t,mul_zero] at q
  exact repeated_impossible g ng nc (minor_zero r t p) (minor_zero r t q)

theorem distinct_leading_zero {g x y : K} (hc : lh g 3=0)
    (e : Secant (lh g 0) (lh g 1) (lh g 2) (lh g 3) (x+y) (x*y)) (H : System g x y) : False := by
  rw [hc] at e
  obtain ⟨bs,bp⟩:=drop_secant e
  have q:=drop_reduction _ _ _ _ _ (LostHead.values g f2) bs bp
  rw [model2,H.middle_two,mul_zero] at q
  exact absdrop_impossible g hc q

theorem repeated_leading_zero {g x : K} (hc : lh g 3=0)
    (hx : value3 (lh g 0) (lh g 1) (lh g 2) (lh g 3) x=0) (H : System g x x) : False := by
  unfold value3 at hx
  rw [hc,zero_mul,add_zero] at hx
  have e:=H.middle_two
  rw [←two_mul] at e
  have q:=quadTwo_zero g x hx e
  exact sqdrop_impossible g hc (quadratic_minor hx q)

theorem no_scalar_system {g x y : K} (ng : g≠0) (H : System g x y) : False := by
  have hx:=(head_value g x).symm.trans H.head_x
  have hy:=(head_value g y).symm.trans H.head_y
  by_cases eq : x=y
  · subst y
    by_cases hc : lh g 3=0
    · exact repeated_leading_zero hc hx H
    · exact repeated_regular ng hc hx H
  · have e:=distinct_secant eq hx hy
    by_cases hc : lh g 3=0
    · exact distinct_leading_zero hc e H
    · exact distinct_regular ng hc e H

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- In an attained central placement all three are actual nonzero
quantities, including the sum of both two-hop products. The physical
middle clocks may coincide and the separate output weights may vanish. -/
theorem central_noncancellation (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ k,A k k=g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4) :
    middleEntry F≠0 ∧ trace g F.leftShift F.rightShift (strictN g 2)≠0 ∧
      b ⬝ᵥ fw (edgeMatrix A g) 8 1≠0 := by
  have n : middleEntry F≠0:=fun lost=>no_scalar_system ng (central_scalar_system F o lo ng hd D at4 lost)
  exact ⟨n,(two_live_iff_entry F o lo ng hd D at4).2 n,(true_mass_iff F D at4).2 n⟩

end RKResearch.Certified.Graded.DepthEight.CentralSecant
