module
public import ERK12AffineCardinalLinear
public import ERK12NativeCardinalPrimitive
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem primitive_quartic_scale (g t : K) :
    (420:K)*132^2*(primitive (cardinalInput g)).eval t=
      7*(132*t)^2*reducedCardinalPair (132*g) (132*t) := by
  simp only [cardinalInput,map_add,primitive_monomial,eval_add,eval_monomial,
    reducedCardinalPair,Nat.cast_ofNat,Nat.reduceAdd]
  field_simp
  <;> ring

private theorem affine_coeff_at_scaled (P : K[X]) (deg : P.degree ≤ 1) (t : K) :
    (132:K)*P.eval t=132*P.coeff 0+P.coeff 1*(132*t) := by
  have ev := congrArg (fun p : K[X]=>p.eval t) (eq_X_add_C_of_degree_le_one deg)
  simp only [eval_add,eval_mul,eval_C,eval_X] at ev
  rw [ev]
  ring

/-- Two genuine affine output polynomials cannot have proportional
fixed-cardinal primitive reads on four distinct other roots, unless
both are actually zero. Uses the unscaled tableau clock variables. -/
theorem actual_cardinal_primitives_forbid_nonzero_affine_pair
    {a g : K} (ne : a≠g) (ha : originalLobattoClockD a=0) (hg : originalLobattoClockD g=0)
    (T : Finset K) (four : 4≤T.card) (roots : ∀ x∈T,originalLobattoClockD x=0 ∧ x≠g)
    (P Q : K[X]) (pdeg : P.degree ≤ 1) (qdeg : Q.degree ≤ 1)
    (read : ∀ x∈T,P.eval x*(primitive (cardinalInput g)).eval x=
      Q.eval x*(primitive (cardinalInput a)).eval x) :
    P=0 ∧ Q=0 := by
  let scale : K → K := fun x=>132*x
  have k : (132:K)≠0 := by norm_num
  have inj : Function.Injective scale := fun _ _ e=>mul_left_cancel₀ k e
  have sroot (x : K) (zero : originalLobattoClockD x=0) : monicScaledClockD (scale x)=0 := by
    change monicScaledClockD (132*x)=0
    rw [scaled_clock_D_from_original,zero,mul_zero]
  let S := T.image scale
  have card : 4≤S.card := by simpa only [S,Finset.card_image_of_injective T inj] using four
  have model (x : K) (hx : x∈S) : monicScaledClockD x=0 ∧ x≠scale g := by
    obtain ⟨z,zt,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨rz,nz⟩ := roots z zt
    exact ⟨sroot z rz,fun e=>nz (inj e)⟩
  have exactRead (x : K) (hx : x∈S) :
      (132*P.coeff 0+P.coeff 1*x)*reducedCardinalPair (scale g) x=
      (132*Q.coeff 0+Q.coeff 1*x)*reducedCardinalPair (scale a) x := by
    obtain ⟨z,zt,rfl⟩ := Finset.mem_image.mp hx
    have z0 : z≠0 := by
      intro e
      have rz := (roots z zt).1
      rw [e] at rz
      norm_num [originalLobattoClockD] at rz
    have guard : (7:K)*(132*z)^2≠0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero k z0))
    apply mul_left_cancel₀ guard
    change (7*(132*z)^2)*((132*P.coeff 0+P.coeff 1*(132*z))*reducedCardinalPair (132*g) (132*z))=
      (7*(132*z)^2)*((132*Q.coeff 0+Q.coeff 1*(132*z))*reducedCardinalPair (132*a) (132*z))
    rw [←affine_coeff_at_scaled P pdeg,←affine_coeff_at_scaled Q qdeg]
    calc
      _ = (132*P.eval z)*((420:K)*132^2*(primitive (cardinalInput g)).eval z) := by
        rw [primitive_quartic_scale]
        ring
      _ = (132*Q.eval z)*((420:K)*132^2*(primitive (cardinalInput a)).eval z) := by
        linear_combination (132*(420:K)*132^2)*read z zt
      _ = _ := by rw [primitive_quartic_scale]; ring
  obtain ⟨p0,p1,q0,q1⟩ := affine_cardinal_pair_four_read_zero
    (fun e=>ne (inj e)) (sroot a ha) (sroot g hg) S card model
    (132*P.coeff 0) (P.coeff 1) (132*Q.coeff 0) (Q.coeff 1) exactRead
  have p0' := (mul_eq_zero.mp p0).resolve_left k
  have q0' := (mul_eq_zero.mp q0).resolve_left k
  constructor
  · rw [eq_X_add_C_of_degree_le_one pdeg,p1,p0',map_zero,zero_mul,zero_add]
  · rw [eq_X_add_C_of_degree_le_one qdeg,q1,q0',map_zero,zero_mul,zero_add]

#print axioms actual_cardinal_primitives_forbid_nonzero_affine_pair

end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
