module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalIntModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceFinalHead
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The two remaining integer time slots. The constant slot
is already handled by the exact symbolic forward-head proof. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open VerticalHistorical (i38_jet_map_coeff)

def QuadraticI3FinalIntUpperFit : Prop :=
    MonicCoefficientModel.coeff (quadraticI3FinalInt 2) (1:Fin 3)=0 ∧
      MonicCoefficientModel.coeff (quadraticI3FinalInt 2) (2:Fin 3)=0

theorem actual_quadratic_I3_W0_of_final_int_upper {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (fit : QuadraticI3FinalIntUpperFit) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  let f:=quadraticI3FinalIntRead a b ha hb
  let p:=quadraticW0I3IncidenceFinalCore a b
  have he:=actual_quadratic_I3_final_int_read a b ha hb 2 (by decide)
  have h1 := i38_jet_map_coeff f 2 p (quadraticI3FinalInt 2) he (1:Fin 3)
  have h2 := i38_jet_map_coeff f 2 p (quadraticI3FinalInt 2) he (2:Fin 3)
  change p.coeff 1=f (MonicCoefficientModel.coeff (quadraticI3FinalInt 2) 1) at h1
  change p.coeff 2=f (MonicCoefficientModel.coeff (quadraticI3FinalInt 2) 2) at h2
  obtain ⟨z1,z2⟩:=fit
  rw [z1,map_zero] at h1
  rw [z2,map_zero] at h2
  apply actual_quadratic_I3_W0_of_final_upper_two a b ha hb
  apply X_pow_dvd_iff.mpr
  intro j hj
  change p.divX.coeff j=0
  rw [coeff_divX]
  have t : j=0 ∨ j=1 := by omega
  rcases t with rfl | rfl
  · exact h1
  · exact h2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
