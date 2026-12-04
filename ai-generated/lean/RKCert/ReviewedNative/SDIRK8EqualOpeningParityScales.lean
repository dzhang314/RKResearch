module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityData
public import RKCert.ReviewedNative.SDIRK8EqualOpeningParity
public import RKCert.ReviewedNative.SDIRK8LegendreDiagonalSemantics

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker IntegerPolyRootReplay.DiagonalGrid
open RegularClock.KroneckerSource RegularClock.FrontClock
open Expressions Interpolation Opening DelayedRatio

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

/-- Identify the two opening variables, keeping the diagonal as a
separate variable. -/
def commonOpeningCircuit : Expressions.F→Circuit
  | .atom a => .atom a
  | .u | .v => .y
  | .add p q => commonOpeningCircuit p ⊞ commonOpeningCircuit q
  | .sub p q => commonOpeningCircuit p ⊟ commonOpeningCircuit q
  | .mul p q => commonOpeningCircuit p ⊠ commonOpeningCircuit q

theorem commonOpeningCircuit_value {R : Type*} [CommRing R] (g u : R) (p : Expressions.F) :
    Kronecker.value g u (commonOpeningCircuit p)=DiagonalGrid.read g u u p := by
  induction p <;> simp_all only [commonOpeningCircuit,Kronecker.value,DiagonalGrid.read]

def pC (i : Fin 3) := commonOpeningCircuit (pF false diagonal .u i)
def dC (i : Fin 3) := commonOpeningCircuit (dF false diagonal .u i)

def centerConstantC (p : Fin 3→Circuit) := intC 4 ⊠ p 0 ⊞ intC 2 ⊠ p 1 ⊞ p 2
def centerLinearC (p : Fin 3→Circuit) := p 1 ⊞ p 2

def evenRawC := centerConstantC pC ⊠ dC 2 ⊟ centerConstantC dC ⊠ pC 2
def oddRawC := centerLinearC pC ⊠ dC 2 ⊞ centerLinearC dC ⊠ pC 2
def scaleC := commonOpeningCircuit (feedF .u) ⊠ powC (commonOpeningCircuit (betaF .u)) 3 ⊠
  commonOpeningCircuit (cubicF .u)
def evenScaledC := scaleC ⊠ intC 16 ⊠ (.atom [0,1]) ⊠ powC .y 4 ⊠ Split337.tensorCircuit evenData
def oddScaledC := scaleC ⊠ intC 8 ⊠ powC .y 4 ⊠ (.y ⊟ intC 2) ⊠ Split337.tensorCircuit oddData

set_option maxRecDepth 2048 in
theorem even_scale_check : Kronecker.check 7 (2^112) evenRawC evenScaledC=true := by decide

set_option maxRecDepth 2048 in
theorem odd_scale_check : Kronecker.check 7 (2^112) oddRawC oddScaledC=true := by decide

theorem even_parity_scale {K : Type*} [Field K] (g u : K) :
    centerConstant4 (coefP false g u)*coefD false g u 2-
      centerConstant4 (coefD false g u)*coefP false g u 2=
    (feed u*beta u^3*cubic u)*16*g*u^4*Split337.tensorRead g u evenData := by
  simpa only [evenRawC,evenScaledC,scaleC,Kronecker.value,centerConstantC,powC_value,intC_value,
    pC,dC,commonOpeningCircuit_value,p_value,d_value,diagonal_value,DiagonalGrid.read,
    feed_value,beta_value,cubic_value,centerConstant4,Split337.tensorCircuit_read,
    IntegerPolyRootReplay.eval,Int.cast_zero,Int.cast_one,Int.cast_ofNat,mul_one,mul_zero,zero_add,add_zero]
    using of_check g u even_scale_check

theorem odd_parity_scale {K : Type*} [Field K] (g u : K) :
    centerLinear (coefP false g u)*coefD false g u 2+
      centerLinear (coefD false g u)*coefP false g u 2=
    (feed u*beta u^3*cubic u)*8*u^4*(u-2)*Split337.tensorRead g u oddData := by
  simpa only [oddRawC,oddScaledC,scaleC,Kronecker.value,centerLinearC,powC_value,intC_value,
    pC,dC,commonOpeningCircuit_value,p_value,d_value,diagonal_value,DiagonalGrid.read,
    feed_value,beta_value,cubic_value,centerLinear,Split337.tensorCircuit_read,Int.cast_ofNat]
    using of_check g u odd_scale_check

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
