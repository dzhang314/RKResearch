module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCofactorClip
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Literal three-slot convolution without reducing a stock
quotient expression. Each product is read in the scalar
ring, with at most three summands per coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel ArchiveQ0 ArchiveQ0.ExteriorPencil
open scoped BigOperators

variable {A : Type*} [CommRing A] [Nontrivial A]

def i38Jet3Convolution (p q : Fin 3→A) : Fin 3→A :=
  ![p 0*q 0,p 0*q 1+p 1*q 0,p 0*q 2+p 1*q 1+p 2*q 0]

theorem i38_jet3_coeff_mul (p q : I38JetModel A 2) (j : Fin 3) :
    MonicCoefficientModel.coeff (p*q) j=i38Jet3Convolution
      (MonicCoefficientModel.coeff p) (MonicCoefficientModel.coeff q) j := by
  let f:=RingHom.id A
  let P:=i38JetPoly f p
  let Q:=i38JetPoly f q
  have e : i38JetMk A 2 (P*Q)=i38JetMap f 2 (p*q) := by
    rw [map_mul,map_mul,i38_jet_map_read f 2 p,i38_jet_map_read f 2 q]
  have eq:=i38_jet_map_coeff f 2 (P*Q) (p*q) e j
  change (P*Q).coeff j.val=MonicCoefficientModel.coeff (p*q) j at eq
  rw [←eq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k=>P.coeff i*Q.coeff k) j.val]
  have a (i : Fin 3) : P.coeff i.val=MonicCoefficientModel.coeff p i :=
    i38_jet_poly_coeff f p i
  have b (i : Fin 3) : Q.coeff i.val=MonicCoefficientModel.coeff q i :=
    i38_jet_poly_coeff f q i
  have a0 : P.coeff 0=MonicCoefficientModel.coeff p (0:Fin 3) := a 0
  have a1 : P.coeff 1=MonicCoefficientModel.coeff p (1:Fin 3) := a 1
  have a2 : P.coeff 2=MonicCoefficientModel.coeff p (2:Fin 3) := a 2
  have b0 : Q.coeff 0=MonicCoefficientModel.coeff q (0:Fin 3) := b 0
  have b1 : Q.coeff 1=MonicCoefficientModel.coeff q (1:Fin 3) := b 1
  have b2 : Q.coeff 2=MonicCoefficientModel.coeff q (2:Fin 3) := b 2
  let w (n k : ℕ):=P.coeff k*Q.coeff (n-k)
  fin_cases j
  · change (∑ k∈Finset.range 1,w 0 k)=_
    rw [Finset.sum_range_one]
    change P.coeff 0*Q.coeff 0=_
    rw [a0,b0] <;> rfl
  · change (∑ k∈Finset.range (1+1),w 1 k)=_
    rw [Finset.sum_range_succ (w 1) 1,Finset.sum_range_one]
    change P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0=_
    rw [a0,b1,a1,b0] <;> rfl
  · change (∑ k∈Finset.range (2+1),w 2 k)=_
    rw [Finset.sum_range_succ (w 2) 2,Finset.sum_range_succ (w 2) 1,Finset.sum_range_one]
    change P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0=_
    rw [a0,b2,a1,b1,a2,b0] <;> rfl

theorem i38_jet3_coeff_add (p q : I38JetModel A 2) (j : Fin 3) :
    MonicCoefficientModel.coeff (p+q) j=
      MonicCoefficientModel.coeff p j+MonicCoefficientModel.coeff q j :=
  coeff_ofCoeffs _ _

theorem i38_jet3_coeff_dot (a b : Vectors (I38JetModel A 2)) (j : Fin 3) :
    MonicCoefficientModel.coeff (dotFour a b) j=
      i38Jet3Convolution (MonicCoefficientModel.coeff (a 0)) (MonicCoefficientModel.coeff (b 0)) j+
      i38Jet3Convolution (MonicCoefficientModel.coeff (a 1)) (MonicCoefficientModel.coeff (b 1)) j+
      i38Jet3Convolution (MonicCoefficientModel.coeff (a 2)) (MonicCoefficientModel.coeff (b 2)) j+
      i38Jet3Convolution (MonicCoefficientModel.coeff (a 3)) (MonicCoefficientModel.coeff (b 3)) j := by
  simp only [dotFour,i38_jet3_coeff_add,i38_jet3_coeff_mul]

theorem i38_jet3_generator_nil : (generator (m:=i38JetTail A 2))^3=0 := by
  apply i38_jet_map_id_inj 2
  rw [map_pow,map_zero]
  have g : i38JetMap (RingHom.id A) 2 generator=i38JetMk A 2 (X:A[X]) := by
    rw [i38JetMap,i38_jet_lift_gen]
  rw [g]
  exact i38_jet_mk_nil (K:=A) 2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
