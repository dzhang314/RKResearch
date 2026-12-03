module

public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticBasis0
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticBasis1
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticBasis2
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticBasis3
public import RKCert.ReviewedNative.SDIRK8OneTwoQuinticBasis4

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay RKCert.Portable.SDIRK8DepthSevenRealDiagonals FiveAffineQuintic
variable {K : Type*} [Field K] [CharZero K]

theorem u_is_affine (g B : K) (rt : eval d42 g=0) :
    aff (fun i=>(uConst i).value g) (fun i=>(uSlope i).value g) B=
      fun i=>earlyQuartic g (sumA.value g) B (x g i) := by
  have base (i : Fin 5) : earlyQuartic g (sumA.value g) 0 (x g i)=(uConst i).value g:=by
    fin_cases i
    · exact uBase0 g rt
    · exact uBase1 g rt
    · exact uBase2 g rt
    · exact uBase3 g rt
    · exact uBase4 g rt
  have slope (i : Fin 5) : (x g i)^2-4*g*x g i+2*g^2=(uSlope i).value g:=by
    fin_cases i
    · exact uDirection0 g rt
    · exact uDirection1 g rt
    · exact uDirection2 g rt
    · exact uDirection3 g rt
    · exact uDirection4 g rt
  funext i
  change (uConst i).value g+B*(uSlope i).value g=_
  rw [←base,←slope]
  unfold earlyQuartic
  ring

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
