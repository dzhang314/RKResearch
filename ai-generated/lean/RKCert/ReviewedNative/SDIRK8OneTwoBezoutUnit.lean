module

public import RKCert.ReviewedNative.SDIRK8OneTwoBezout0
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout1
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout2
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout3
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout4
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout5
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout6
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout7
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout8
public import RKCert.ReviewedNative.SDIRK8OneTwoBezout9

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
open IntegerPolyRootReplay RKCert.Portable.SDIRK8DepthSevenRealDiagonals FiveAffineQuintic
variable {K : Type*} [Field K] [CharZero K]

/-- An integer-denominator identity in the original diagonal algebra, not a
single-residue assertion. No irreducibility assumption is required. -/
theorem no_common_square_root (g B : K) (rt : eval d42 g=0)
    (h0 : powerRead (fun i=>(squareF0 i).value g) B=0)
    (h1 : powerRead (fun i=>(squareF1 i).value g) B=0) : False := by
  have e0:=squareUnit0 g rt
  have e1:=squareUnit1 g rt
  have e2:=squareUnit2 g rt
  have e3:=squareUnit3 g rt
  have e4:=squareUnit4 g rt
  have e5:=squareUnit5 g rt
  have e6:=squareUnit6 g rt
  have e7:=squareUnit7 g rt
  have e8:=squareUnit8 g rt
  have e9:=squareUnit9 g rt
  have unit : (bez0.value g*B^0+bez1.value g*B^1+bez2.value g*B^2+bez3.value g*B^3+bez4.value g*B^4)*powerRead (fun i=>(squareF0 i).value g) B+
      (bez5.value g*B^0+bez6.value g*B^1+bez7.value g*B^2+bez8.value g*B^3+bez9.value g*B^4)*powerRead (fun i=>(squareF1 i).value g) B=1:=by
    norm_num [powerRead,Fin.sum_univ_succ]
    linear_combination e0+B^1*e1+B^2*e2+B^3*e3+B^4*e4+B^5*e5+B^6*e6+B^7*e7+B^8*e8+B^9*e9
  rw [h0,h1,mul_zero,mul_zero,add_zero] at unit
  exact zero_ne_one unit

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo.Squared
