module

public import RKCert.ReviewedNative.PolynomialQuadraticNormProjection
public import RKCert.ReviewedNative.ScalarFibreRepresentedNumerator
public import RKCert.ReviewedNative.SDIRK8SingularProjectionOneData
import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! The two already-paid fourth-clock forms cannot both vanish
when the other opening satisfies the clean quadratic equation.
The first norm keeps its degree in characteristic eleven. -/
namespace RKResearch.Certified.Graded.VerticalSexticProjection.One
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open Bivariate Bivariate.QuadraticNorm

def cleanNormDiagonal : ZP := [36,-25776,3984384,-311638944,15239210800,-510295227648,12233725748096,-213662329839872,2695075807578112,-23225558597921792,108500413521332224,209075581289250816,-7645327255370929152,53295277010770636800,-65119441783429877760,-1750464938505946521600,15019972289059238645760,-47060697768337690214400,-94527208632283435008000,1515214077251396220518400,-5722885828678565681971200,481974169572481646592000,96285980358378240933888000,-528637492614309054971904000,1667191319963067733180416000,-3591715627045330126110720000,5524599743370939940208640000,-6103955138612412190556160000,4774277639266889399009280000,-2556498803150410481664000000,881753612846491710259200000,-174129070071720443904000000,14685584222916182016000000]
def cleanNormQuotient : ZP := [4,4,3,5,5,6,4,8,1,5,7,7,1,9,5,9,4,1,2,10,0,2,1,7,7,7,0,4,6,9,3,5,10,6]
def cleanNormMultiplier : ZP := [1,5,3,7,4,2,3,1,7,7,8,0,5,6,9,4,0,8,1,1,2,6,7,2,1,0,7,4,9,10,1,4]
def cleanNormCorrection : ZP := [1,4,32,24,327,5020,8349,14998,26754,37276,45164,59115,69201,86208,101798,120290,150652,176333,208928,225610,259812,287975,307886,310727,330692,368543,365203,377725,402152,423948,409543,392559,409223,405014,401339,387618,406887,393541,369668,375127,357169,351241,327680,331709,320076,298906,296665,282397,265562,222051,200171,177774,142938,133094,119098,103397,79763,61709,41154,20417,12077,4613,1521,665,169,70]

theorem cleanNormDiagonal_checked :
    equalCheck 162259276829213363391578010288128 (normExpr (forms 0)) (.atom cleanNormDiagonal)=true := by decide

set_option maxRecDepth 2048 in
theorem cleanNormInverse_checked :
    ReducedNumerator.certified 11 cleanNormDiagonal [1] cleanNormMultiplier
      cleanNormQuotient cleanNormCorrection (normExpr (forms 1)) 34359738368=true := by decide

theorem clean_forms_excluded {K : Type*} [Field K] [CharZero K] (g v : K)
    (clean : 1+2*v-v^2=0) (r0 : Bivariate.value g v (forms 0)=0)
    (r1 : Bivariate.value g v (forms 1)=0) : False := by
  have d0 : eval cleanNormDiagonal g=0 :=
    (eq_of_packed g cleanNormDiagonal_checked).symm.trans (norm_read_zero g v clean _ r0)
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have nz := ReducedNumerator.physical_ne_zero (S:=ZMod 11) 11 cleanNormDiagonal [1]
    cleanNormMultiplier cleanNormQuotient cleanNormCorrection cleanNormDiagonal.dropLast
    (14685584222916182016000000) (normExpr (forms 1)) (by decide) (by decide) (by decide) (by decide)
    cleanNormInverse_checked (by simp [IntegerPolyRootReplay.eval]) g d0
  exact nz (norm_read_zero g v clean _ r1)

end RKResearch.Certified.Graded.VerticalSexticProjection.One
