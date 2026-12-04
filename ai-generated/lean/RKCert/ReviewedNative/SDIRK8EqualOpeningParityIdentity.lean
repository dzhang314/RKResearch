module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityData

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def parityLeft : Circuit :=
  Split337.tensorCircuit carrierMult ⊠ Split337.tensorCircuit Split337.carrierData ⊞
  Split337.tensorCircuit evenMult ⊠ Split337.tensorCircuit evenData ⊞
  Split337.tensorCircuit oddMult ⊠ Split337.tensorCircuit oddData

def parityRight : Circuit := intC parityCertificateConstant ⊠ powC (.y ⊟ intC 2) 2

set_option maxRecDepth 2048 in
set_option exponentiation.threshold 512 in
/-- Both sides have diagonal degree at most 14. The total signed
coefficient bound is below 2^480. -/
theorem parity_integer_check : Kronecker.check 15 (2^480) parityLeft parityRight=true := by decide

theorem primitive_parity_identity {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    Split337.tensorRead g u carrierMult*Split337.carrier g u+
      Split337.tensorRead g u evenMult*Split337.tensorRead g u evenData+
      Split337.tensorRead g u oddMult*Split337.tensorRead g u oddData=
      (parityCertificateConstant:R)*(u-2)^2 := by
  simpa only [parityLeft,parityRight,Split337.tensorCircuit_read,Kronecker.value,
    Split337.carrier,intC_value,powC_value,Int.cast_ofNat] using of_check g u parity_integer_check

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
