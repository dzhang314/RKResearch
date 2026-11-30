module
public import SDIRKSevenNormalizedVector
public import SDIRKSevenAACubicNormProgramSound
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace RKResearch.Certified.MixedResidue.TowerVector

open RKResearch.FiniteFreeResidueLift RKResearch.Certified.MixedResidue.AAFour Polynomial
open scoped BigOperators

noncomputable section

variable {A R : Type*} [Arithmetic A] [CommRing R]
local instance : Arithmetic R := ringArith R

/-- Compose executable arithmetic denotations without quotient reduction
in the abstract target. -/
def embedProgram {T : Type*} [CommRing T] (h : ProgramMap A R) (g : R→+*T) :
    @ProgramMap A T _ (ringArith T) := by
  letI : Arithmetic T := ringArith T
  refine ⟨fun a=>g (h.f a),?_,?_,?_,?_,?_⟩
  · intro n
    rw [h.int]
    exact map_intCast g n
  · intro a b
    rw [h.add]
    exact map_add g _ _
  · intro a b
    rw [h.mul]
    exact map_mul g _ _
  · intro a
    rw [h.neg]
    exact map_neg g _
  · intro a
    rw [h.inv]
    exact map_zero g

theorem ure_ofFn {B : Type*} {T : Type*} [CommRing T]
    (f : B→T) (x : T) (n : ℕ) (q : Fin n→B) :
    ure f x (List.ofFn q)=∑ i : Fin n,f (q i)*x^i.val := by
  induction n with
  | zero => simp [ure]
  | succ n ih =>
    rw [List.ofFn_succ,ure_cons,Fin.sum_univ_succ,ih]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    apply congrArg (f (q 0)+·)
    apply Finset.sum_congr rfl
    intro i _
    ring

section Relative
variable {d : Nat} (h : ProgramMap A R) (a : Fin (d+2)→A) (inv : A)
abbrev normalPolynomial : R[X] := finiteMonic (fun i=>h.f (a i)) (h.f inv)
abbrev NormalTarget := MonicQuotient.Q (normalPolynomial h a inv)
abbrev normalRoot : NormalTarget h a inv := MonicQuotient.root (normalPolynomial h a inv)

theorem normalizedVec_relation (lead : h.f (inv*a (Fin.last (d+1)))=1) :
    ure (fun u=>algebraMap R (NormalTarget h a inv) (h.f u))
      (normalRoot h a inv) (normalizedVec a inv).val=(normalRoot h a inv)^(d+1) := by
  let q := normalPolynomial h a inv
  let D := NormalTarget h a inv
  let φ := algebraMap R D
  let z := normalRoot h a inv
  let b := fun i : Fin (d+2)=>h.f inv*h.f (a i)
  have t : q.eval₂ φ z=0 := (MonicQuotient.eval₂_root q q).trans (MonicQuotient.mk_self q)
  change (finitePolynomial b).eval₂ φ z=0 at t
  rw [finitePolynomial_eval₂,Fin.sum_univ_castSucc] at t
  have bh : b (Fin.last (d+1))=1 := by rw [h.mul] at lead; exact lead
  simp only [bh,map_one,one_mul,Fin.val_last] at t
  change ure (fun u=>φ (h.f u)) z (List.ofFn (fun i : Fin (d+1)=>-(inv*a i.castSucc)))=z^(d+1)
  rw [ure_ofFn]
  simp only [h.neg,h.mul,map_neg]
  have sum :
      (∑ i : Fin (d+1), -(φ (b i.castSucc))*z^i.val)=
        -(∑ i : Fin (d+1), φ (b i.castSucc)*z^i.val) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact neg_mul (φ (b i.castSucc)) (z^i.val)
  change (∑ i : Fin (d+1), -(φ (b i.castSucc))*z^i.val)=_
  rw [sum]
  exact neg_eq_iff_add_eq_zero.mpr (by simpa only [Fin.val_castSucc] using t)

/-- Any flag checking zero in the arithmetic base and the one literal
leading inverse give a sound executable monic stage of arbitrary width. -/
def normalizedRead (zero : A→Bool) (zz : ∀ x,zero x=true→h.f x=0)
    (lead : h.f (inv*a (Fin.last (d+1)))=1) :
    @ProgramMap (Vec A d) (NormalTarget h a inv)
      (gOps zero (normalizedVec a inv)) (ringArith (NormalTarget h a inv)) :=
  vectorRead (embedProgram h (algebraMap R (NormalTarget h a inv))) (normalRoot h a inv)
    zero (fun x hx=>by change algebraMap R _ (h.f x)=0; rw [zz x hx,map_zero])
    (normalizedVec a inv) (normalizedVec_relation h a inv lead)

end Relative

#print axioms normalizedVec_relation
#print axioms normalizedRead

end
end RKResearch.Certified.MixedResidue.TowerVector
end
