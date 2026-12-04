module

public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedProjectionData
public import RKCert.ReviewedNative.SDIRK8NegativeRepeatedEven
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open RKResearch IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock

local infixl:65 " ⊞ " => Circuit.add
local infixl:70 " ⊠ " => Circuit.mul

def negativeProjectionLeftC :=
  Split337.tensorCircuit negativeProjectionCarrierFactor ⊠ Split337.tensorCircuit Split337.carrierData ⊞
  Split337.tensorCircuit negativeProjectionEvenFactor ⊠ Split337.tensorCircuit evenData

def negativeProjectionRightC := intC 163840 ⊠ powC (.atom [0,1]) 6 ⊠ .atom negativeProjectionData

set_option maxRecDepth 4096 in
/-- Diagonal degrees at most 80 and combined coefficient bound below
2^234, verified before interpreting the integer arithmetic. -/
theorem negative_projection_check : check 81 (2^235)
    negativeProjectionLeftC negativeProjectionRightC=true := by decide

theorem negative_projection_identity {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    Split337.tensorRead g u negativeProjectionCarrierFactor*Split337.carrier g u+
      Split337.tensorRead g u negativeProjectionEvenFactor*Split337.tensorRead g u evenData=
      (163840:R)*g^6*IntegerPolyRootReplay.eval negativeProjectionData g := by
  have readG : IntegerPolyRootReplay.eval [0,1] g=g := by
    simp [IntegerPolyRootReplay.eval]
  simpa only [negativeProjectionLeftC,negativeProjectionRightC,Split337.tensorCircuit_read,
    Split337.carrier,powC_value,readG,intC_value,Kronecker.value,Int.cast_ofNat] using
    of_check g u negative_projection_check

theorem negative_projection_root {K : Type*} [Field K] [CharZero K] (g u : K) (ng : g≠0)
    (D0 : Split337.carrier g u=0) (E0 : Split337.tensorRead g u evenData=0) :
    IntegerPolyRootReplay.eval negativeProjectionData g=0 := by
  have h := negative_projection_identity g u
  simp only [D0,E0,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (by norm_num : (163840:K)≠0) (pow_ne_zero 6 ng))

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
