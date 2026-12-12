module

public import RKCert.ReviewedNative.ValuationMonicTimeJetModel

@[expose] public section

/-! Finitely many matching coefficients give the exact short
quotient equality; no zero tail or actual root is claimed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial MonicCoefficientModel

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Nontrivial A]

theorem i38_jet_mk_of_coeff {n : ℕ} (f : R→+*S) (ϕ : A→+*S)
    (P : R[X]) (q : I38JetModel A n)
    (fit : ∀j : Fin (n+1),f (P.coeff j.val)=ϕ (MonicCoefficientModel.coeff q j)) :
    i38JetMk S n (P.map f)=i38JetMap ϕ n q := by
  rw [i38_jet_map_read]
  apply (i38_jet_mk_eq_iff _ _).mpr
  apply X_pow_dvd_iff.mpr
  intro i hi
  let j : Fin (n+1):=⟨i,hi⟩
  change ((P.map f)-i38JetPoly ϕ q).coeff j.val=0
  rw [coeff_sub,coeff_map,i38_jet_poly_coeff,fit j,sub_self]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
