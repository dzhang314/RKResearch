module

public import RKCert.ReviewedNative.ValuationMonicTimeJetModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38GateQExpr
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two rear cofactors can be read only through degree two.
Their omitted tails are multiplied by a pair already carrying
two copies of X. The proof uses the stock power quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel ArchiveQ0
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model (gateOf)
open _root_.RKResearch.Certified.PolynomialFourColumnGuard (undo residualCofactors)

variable {A : Type*} [CommRing A] [Nontrivial A]

theorem i38_jet_map_id_inj (n : ℕ) : Function.Injective (i38JetMap (RingHom.id A) n) := by
  intro p q h
  let f:=RingHom.id A
  have eq : i38JetMk A n (i38JetPoly f p)=i38JetMap f n q :=
    ((i38_jet_map_read f n p).symm.trans h)
  apply Model.eq_fields
  intro j
  have e:=i38_jet_map_coeff f n (i38JetPoly f p) q eq j
  rw [i38_jet_poly_coeff] at e
  exact e

theorem i38_jet_model_coeff_sub {n : ℕ} (p q : I38JetModel A n) (j : Fin (n+1)) :
    MonicCoefficientModel.coeff (p-q) j=
      MonicCoefficientModel.coeff p j-MonicCoefficientModel.coeff q j := by
  change MonicCoefficientModel.coeff (minus p q) j=_
  simp only [minus,plus,neg,MonicCoefficientModel.scale,coeff_ofCoeffs,neg_one_mul,sub_eq_add_neg]

def I38TimeOrder (k : ℕ) (p : I38JetModel A 4) : Prop :=
  ∀ j : Fin 5,j.val < k→MonicCoefficientModel.coeff p j=0

theorem i38_time_order_product_zero (p q : I38JetModel A 4)
    (hp : I38TimeOrder 2 p) (hq : I38TimeOrder 3 q) : p*q=0 := by
  let f:=RingHom.id A
  have hz (k : ℕ) (r : I38JetModel A 4) (kle : k≤5) (rord : I38TimeOrder k r) :
      (X:A[X])^k∣i38JetPoly f r := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    let t : Fin 5:=⟨j,lt_of_lt_of_le hj kle⟩
    change (i38JetPoly f r).coeff t.val=0
    rw [i38_jet_poly_coeff,show MonicCoefficientModel.coeff r t=0 from rord t hj,map_zero]
  have d : (X:A[X])^5∣i38JetPoly f p*i38JetPoly f q := by
    have e:=mul_dvd_mul (hz 2 p (by decide) hp) (hz 3 q (by decide) hq)
    rw [←pow_add] at e
    exact e
  apply i38_jet_map_id_inj 4
  rw [map_mul,map_zero,i38_jet_map_read f 4 p,i38_jet_map_read f 4 q,←map_mul]
  exact (i38_jet_mk_zero_iff _).mpr d

theorem i38_time_gate_clip (r s : Fin 4→I38JetModel A 4)
    (h₀ : r 0=s 0) (h₁ : r 1=s 1) (z₀ : I38TimeOrder 2 (r 0)) (z₁ : I38TimeOrder 2 (r 1))
    (h₂ : I38TimeOrder 3 (r 2-s 2)) (h₃ : I38TimeOrder 3 (r 3-s 3)) :
    gateOf r=gateOf s := by
  apply sub_eq_zero.mp
  have e : gateOf r-gateOf s=r 0*(r 3-s 3)-r 1*(r 2-s 2) := by
    simp only [gateOf,h₀,h₁]
    ring
  rw [e,i38_time_order_product_zero _ _ z₀ h₃,i38_time_order_product_zero _ _ z₁ h₂,sub_self]

theorem i38_time_reduced_q012_clip (g u v : I38JetModel A 4) (r s : Fin 4→I38JetModel A 4)
    (h₀ : r 0=s 0) (h₁ : r 1=s 1) (z : I38TimeOrder 2 (rearGuard v))
    (h₂ : I38TimeOrder 3 (r 2-s 2)) :
    reducedCofactors g u v r 0=reducedCofactors g u v s 0 ∧
      reducedCofactors g u v r 1=reducedCofactors g u v s 1 ∧
      reducedCofactors g u v r 2=reducedCofactors g u v s 2 := by
  have tail : rearGuard v*(r 2-s 2)=0 := i38_time_order_product_zero _ _ z h₂
  refine ⟨?_,?_,?_⟩
  · simp [reducedCofactors,undo,residualCofactors,h₀]
  · simp [reducedCofactors,undo,residualCofactors,h₀,h₁]
  · apply sub_eq_zero.mp
    have e : reducedCofactors g u v r 2-reducedCofactors g u v s 2=
        g*(rearGuard v*(r 2-s 2)) := by
      simp [reducedCofactors,undo,residualCofactors,h₀] <;> ring
    rw [e,tail,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
