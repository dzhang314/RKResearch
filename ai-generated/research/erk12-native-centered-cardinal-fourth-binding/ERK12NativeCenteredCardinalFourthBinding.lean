module
public import ERK12NativeCenteredCardinalFourthLinear
public import ERK12NativeTwoFreeCardinalColumns
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem center_fourth_original_D (x : K) :
    centerFourthD (2*x-1)=8*originalLobattoClockD x := by
  simp only [centerFourthD,originalLobattoClockD]
  ring

/-- Exact normalization for the literal anchored primitive
used by the original order proof, not a virtual primitive. -/
theorem center_fourth_literal_primitive (g x : K) :
    (5:K)*(primitive (cardinalInput g)).eval x=
      11979*(2*x)^2*centerFourthRead (2*g-1) (2*x-1) := by
  simp only [cardinalInput,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,centerFourthRead,
    map_add,primitive_monomial,eval_add,eval_monomial,Nat.cast_ofNat,Nat.reduceAdd]
  field_simp
  <;> ring

/-- Two actual anchored cardinal primitives at distinct true
labels cannot both be the same weight times affine reads
on the four distinct model labels off the last free one. -/
theorem two_literal_cardinal_primitives_not_affine_off_last
    (S : Finset K) (four : S.card=4)
    (roots : ∀ x ∈ S,originalLobattoClockD x=0)
    {α γ : K} (ag : α ≠ γ) (αr : originalLobattoClockD α=0)
    (γr : originalLobattoClockD γ=0) (off : ∀ x ∈ S,x ≠ γ)
    (z : K→K) (P Q : K[X]) (Pd : P.natDegree ≤ 1) (Qd : Q.natDegree ≤ 1)
    (readP : ∀ x ∈ S,(primitive (cardinalInput α)).eval x=z x*P.eval x)
    (readQ : ∀ x ∈ S,(primitive (cardinalInput γ)).eval x=z x*Q.eval x) : False := by
  let center (x : K) := 2*x-1
  have inj : Function.Injective center := by
    intro a b h
    change (2:K)*a-1=2*b-1 at h
    linear_combination (1/2:K)*h
  let s := center α
  let t := center γ
  let M := S.image center
  have m4 : M.card=4 := by
    change (S.image center).card=4
    rw [Finset.card_image_of_injective _ inj,four]
  have D0 (x : K) (xr : originalLobattoClockD x=0) : centerFourthD (center x)=0 := by
    change centerFourthD (2*x-1)=0
    rw [center_fourth_original_D,xr,mul_zero]
  have h (x : K) (xr : originalLobattoClockD x=0) (xγ : x ≠ γ) :
      centerFourthFactor t (center x)=0 := by
    have paid := center_fourth_factor_identity t (center x)
    rw [D0 x xr,show centerFourthD t=0 from D0 γ γr,sub_self] at paid
    exact (mul_eq_zero.mp paid).resolve_left
      (sub_ne_zero.mpr (fun eq=>xγ (inj eq)))
  have test (y : K) (ym : y ∈ M) : centerFourthFactor t y=0 := by
    obtain ⟨x,xs,rfl⟩ := Finset.mem_image.mp ym
    exact h x (roots x xs) (off x xs)
  let a := Q.coeff 0+Q.coeff 1/2
  let b := Q.coeff 1/2
  let c := -(P.coeff 0+P.coeff 1/2)
  let e := -(P.coeff 1/2)
  have pr (x : K) : c+e*center x=-P.eval x := by
    have eq := congrArg (fun R : K[X]=>R.eval x) (eq_X_add_C_of_natDegree_le_one Pd)
    change P.eval x=(C (P.coeff 1)*X+C (P.coeff 0)).eval x at eq
    simp only [eval_add,eval_mul,eval_X,eval_C] at eq
    dsimp only [c,e,center]
    linear_combination eq
  have qr (x : K) : a+b*center x=Q.eval x := by
    have eq := congrArg (fun R : K[X]=>R.eval x) (eq_X_add_C_of_natDegree_le_one Qd)
    change Q.eval x=(C (Q.coeff 1)*X+C (Q.coeff 0)).eval x at eq
    simp only [eval_add,eval_mul,eval_X,eval_C] at eq
    dsimp only [a,b,center]
    linear_combination -eq
  have rel (y : K) (ym : y ∈ M) :
      (a+b*y)*centerFourthRead s y+(c+e*y)*centerFourthRead t y=0 := by
    obtain ⟨x,xs,rfl⟩ := Finset.mem_image.mp ym
    rw [pr x,qr x]
    have unit : (11979:K)*(2*x)^2≠0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2
        (mul_ne_zero (by norm_num) (ERK12.original_fixed_root_nonzero (roots x xs))))
    apply mul_left_cancel₀ unit
    have p := center_fourth_literal_primitive α x
    have q := center_fourth_literal_primitive γ x
    change 5*(primitive (cardinalInput α)).eval x=11979*(2*x)^2*centerFourthRead s (center x) at p
    change 5*(primitive (cardinalInput γ)).eval x=11979*(2*x)^2*centerFourthRead t (center x) at q
    rw [readP x xs] at p
    rw [readQ x xs] at q
    linear_combination -(Q.eval x)*p+P.eval x*q
  obtain ⟨a0,b0,_,_⟩ := center_fourth_no_affine_relation M m4
    (fun h=>ag (inj h)) (D0 γ γr) (h α αr ag) test rel
  obtain ⟨x,xs⟩ := Finset.card_pos.mp (show 0<S.card by rw [four]; decide)
  have bad : Q.eval x=0 := by rw [←qr x,a0,b0,zero_mul,zero_add]
  exact cardinal_input_primitive_nonzero γ x γr (roots x xs)
    (by rw [readQ x xs,bad,mul_zero])

#print axioms center_fourth_literal_primitive
#print axioms two_literal_cardinal_primitives_not_affine_off_last
end
end RKResearch.Certified.Graded.ERK12.CardinalPair
end
