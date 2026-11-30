module
public import SDIRKSevenFractionFreeSquare
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare

open Polynomial
open scoped Polynomial BigOperators

noncomputable section
variable {K : Type*} [Field K]

def omittedClockPoly (x : Fin 7→K) (i : Fin 7) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, (X-C (x j))

def clockDen (x : Fin 7→K) (i : Fin 7) : K :=
  ∏ j ∈ Finset.univ.erase i,(x i-x j)

def clockMoment (x a : Fin 7→K) (k : Nat) : K :=
  ∑ j : Fin 7,a j*(x j)^k

def clockCardinal (z : K) (x : Fin 7→K) (i : Fin 7) : K :=
  ∑ k : Fin 7,(omittedClockPoly x i).coeff k.val*(z^k.val/(k.val+1:K))

theorem omittedClockPoly_degree (x : Fin 7→K) (i : Fin 7) :
    (omittedClockPoly x i).natDegree=6 := by
  unfold omittedClockPoly
  rw [Polynomial.natDegree_prod_of_monic (Finset.univ.erase i) (fun j=>X-C (x j)) (fun j _=>monic_X_sub_C (x j))]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

theorem omittedClockPoly_coeff6 (x : Fin 7→K) (i : Fin 7) :
    (omittedClockPoly x i).coeff 6=1 := by
  rw [←omittedClockPoly_degree x i]
  change (omittedClockPoly x i).Monic
  unfold omittedClockPoly
  exact Polynomial.monic_prod_of_monic _ _ (fun j _=>monic_X_sub_C (x j))

theorem omittedClockPoly_coeff5 (x : Fin 7→K) (i : Fin 7) :
    (omittedClockPoly x i).coeff 5=x i-∑ j : Fin 7,x j := by
  have e : (omittedClockPoly x i).nextCoeff=(omittedClockPoly x i).coeff 5 := by
    simp [nextCoeff,omittedClockPoly_degree x i]
  rw [←e,omittedClockPoly,Monic.nextCoeff_prod _ _ (fun j _=>monic_X_sub_C (x j))]
  simp only [nextCoeff_X_sub_C,Finset.sum_neg_distrib]
  have q := Finset.sum_erase_add (s:=Finset.univ) x (Finset.mem_univ i)
  rw [←q]
  ring

theorem omittedClockPoly_eval (x : Fin 7→K) (i j : Fin 7) :
    (omittedClockPoly x i).eval (x j)=if j=i then clockDen x i else 0 := by
  unfold omittedClockPoly
  simp only [eval_prod,eval_sub,eval_X,eval_C]
  by_cases e : j=i
  · rw [e,if_pos rfl]
    rfl
  · rw [if_neg e]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩) (sub_self _)

theorem omittedClockPoly_contraction (x b : Fin 7→K) (i : Fin 7) :
    clockDen x i*b i=∑ k : Fin 7,(omittedClockPoly x i).coeff k.val*clockMoment x b k.val := by
  let p := omittedClockPoly x i
  have calc₀ : (∑ j : Fin 7,b j*p.eval (x j))=clockDen x i*b i := by
    change (∑ j : Fin 7,b j*(omittedClockPoly x i).eval (x j))=_
    simp_rw [omittedClockPoly_eval,mul_ite,mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mul_comm]
  rw [←calc₀]
  have sums (t : K) : p.eval t=∑ k : Fin 7,p.coeff k.val*t^k.val := by
    let f (k : Nat) := p.coeff k*t^k
    change p.eval t=∑ k : Fin 7,f k.val
    rw [Fin.sum_univ_eq_sum_range f 7]
    change p.eval t=∑ k ∈ Finset.range 7,p.coeff k*t^k
    exact eval_eq_sum_range' (by dsimp [p]; rw [omittedClockPoly_degree x i]; decide) t
  simp_rw [sums,Finset.mul_sum,clockMoment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>by ring)

/-- Literal weight reads at all seven sites, allowing clock collisions
and no positivity, uniqueness, or nonzero cardinal denominator. -/
theorem clockDen_mul_weight (z : K) (x b : Fin 7→K)
    (mom : ∀ k : Fin 7,clockMoment x b k.val=z^k.val/(k.val+1:K)) (i : Fin 7) :
    clockDen x i*b i=clockCardinal z x i := by
  rw [omittedClockPoly_contraction,clockCardinal]
  simp_rw [mom]

/-- The vanished degree 0..4 moments force the un-divided adjoint
cardinal on the same seven physical sites to be affine. -/
theorem clockDen_mul_adjoint (x r : Fin 7→K)
    (mom : ∀ k : Fin 5,clockMoment x r k.val=0) (i : Fin 7) :
    clockDen x i*r i=clockMoment x r 6+(x i-∑ j : Fin 7,x j)*clockMoment x r 5 := by
  rw [omittedClockPoly_contraction]
  change (∑ k : Fin (5+2),(omittedClockPoly x i).coeff k.val*clockMoment x r k.val)=_
  rw [Fin.sum_univ_add]
  have z : (∑ k : Fin 5,(omittedClockPoly x i).coeff (k.castAdd 2).val*
      clockMoment x r (k.castAdd 2).val)=0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [Fin.val_castAdd,mom,mul_zero]
  rw [z,zero_add,Fin.sum_univ_succ,Fin.sum_univ_succ]
  norm_num [omittedClockPoly_coeff5,omittedClockPoly_coeff6]
  ring

#print axioms clockDen_mul_weight
#print axioms clockDen_mul_adjoint
end
end RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare
end
