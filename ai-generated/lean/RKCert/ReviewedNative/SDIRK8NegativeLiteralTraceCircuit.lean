module

public import RKCert.ReviewedNative.SDIRK8NegativeCubicCircuit
public import RKCert.ReviewedNative.BivariateFibreInverse

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock.KroneckerSource RegularClock.FrontClock Primitive.Occupied
open NativePencilProjection

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def negativeJ : Circuit :=
  powC diagonalC 2 ⊠ (strictC.xz⊠mixedC.xx ⊟ mixedC.xz⊠strictC.xx)
def negativeS : Circuit :=
  intC (-1) ⊠ diagonalC ⊠
    (strictC.xz⊠mixedC.zx ⊞ strictC.zz⊠mixedC.xx ⊟ mixedC.xz⊠strictC.zx ⊟ mixedC.zz⊠strictC.xx)
def negativeT : Circuit := strictC.zz⊠mixedC.zx ⊟ mixedC.zz⊠strictC.zx

/-- Trace of the collision-safe cubic in the dimensionless shift.
The moment conversion from full clocks is homogeneous. -/
def negativeTraceC : Circuit :=
  let J := negativeJ
  let S := negativeS ⊟ intC 2 ⊠ negativeJ
  let T := negativeT ⊟ negativeS ⊞ negativeJ
  let q (k : ℕ) := negativeCubicCList.getD k (intC 0)
  intC 2 ⊠ q 0 ⊠ powC J 3 ⊞ q 1 ⊠ S ⊠ powC J 2 ⊞
    q 2 ⊠ (powC S 2 ⊟ intC 2 ⊠ T ⊠ J) ⊠ J ⊞
    q 3 ⊠ (powC S 3 ⊟ intC 3 ⊠ S ⊠ T ⊠ J)

/-- Only the two literal word rows are used; no normalized historical
polynomial convention appears in this equality. -/
theorem negative_JST_read {R : Type*} [CommRing R] (g u : R) :
    Kronecker.value g u negativeJ=sharedClockJ g u ∧
    Kronecker.value g u negativeS=sharedClockS g u ∧
    Kronecker.value g u negativeT=sharedClockT g u := by
  rw [sharedClockJ,sharedClockS,sharedClockT,←strictC_value,←mixedC_value]
  simp only [negativeJ,negativeS,negativeT,RegularClock.FrontClock.square,
    RegularClock.FrontClock.linear,RegularClock.FrontClock.constant,Kronecker.value,
    powC_value,intC_value,Int.cast_neg,Int.cast_one,biValue,diagonalC,
    IntegerPolyRootReplay.eval,Int.cast_zero,mul_zero,add_zero,mul_one,zero_add,neg_mul,one_mul]
  exact ⟨True.intro,True.intro,True.intro⟩

theorem negative_literal_trace_read {K : Type*} [Field K] (g u : K) :
    Kronecker.value g u negativeTraceC=negativeTrace g u := by
  obtain ⟨j,s,t⟩ := negative_JST_read g u
  have q (i : ℕ) :
      Kronecker.value g u (negativeCubicCList.getD i (intC 0))=(negativeCubic g u).coeff i :=
    negative_cubic_C_coeff g u i
  simp only [negativeTraceC,Kronecker.value,powC_value,intC_value,Int.cast_ofNat,j,s,t,q,negativeTrace]

noncomputable def negativeTracePoly : NativePencilProjection.TPoly :=
  circuitPolynomial negativeTraceC

theorem negative_trace_poly_read {K : Type*} [Field K] (g u : K) :
    tEval g u negativeTracePoly=negativeTrace g u := by
  rw [negativeTracePoly,pencil_circuit_read,negative_literal_trace_read]

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
