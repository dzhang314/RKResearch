module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCofactorClip
import Mathlib.Tactic.Ring

@[expose] public section

/-! Clipping a pair minor preserves its short product
coefficients. The quotient proof has no numeric data. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel

variable {A : Type*} [CommRing A] [Nontrivial A]

theorem i38_time_order_mul_left (k : ℕ) (n : k≤5)
    (p q : I38JetModel A 4) (tail : I38TimeOrder k q) :
    I38TimeOrder k (p*q) := by
  let f:=RingHom.id A
  let P:=i38JetPoly f p
  let Q:=i38JetPoly f q
  have hQ : (X:A[X])^k∣Q := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    let j : Fin 5:=⟨i,lt_of_lt_of_le hi n⟩
    change (i38JetPoly f q).coeff j.val=0
    rw [i38_jet_poly_coeff]
    exact tail j hi
  have hprod : (X:A[X])^k∣P*Q := hQ.mul_left P
  have e : i38JetMk A 4 (P*Q)=i38JetMap f 4 (p*q) := by
    rw [map_mul,map_mul,i38_jet_map_read f 4 p,i38_jet_map_read f 4 q]
  intro j hj
  have val:=i38_jet_map_coeff f 4 (P*Q) (p*q) e j
  change (P*Q).coeff j.val=MonicCoefficientModel.coeff (p*q) j at val
  exact val.symm.trans (X_pow_dvd_iff.mp hprod j.val hj)

theorem i38_time_order_eq_coeff (k : ℕ) (p q : I38JetModel A 4)
    (h : I38TimeOrder k (p-q)) (j : Fin 5) (lt : j.val<k) :
    MonicCoefficientModel.coeff p j=MonicCoefficientModel.coeff q j := by
  have eq:=h j lt
  rw [i38_jet_model_coeff_sub] at eq
  exact sub_eq_zero.mp eq

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
