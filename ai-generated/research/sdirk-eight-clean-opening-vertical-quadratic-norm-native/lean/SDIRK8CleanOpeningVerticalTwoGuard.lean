module

public import RKCert.ReviewedNative.PolynomialQuadraticNormProjection
public import RKCert.ReviewedNative.ScalarFibreRepresentedNumerator
public import RKCert.ReviewedNative.SDIRK8SingularProjectionTwoData
import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! The two already-paid fourth-clock forms cannot both vanish
when the other opening satisfies the clean quadratic equation.
The first norm keeps its degree in characteristic eleven. -/
namespace RKResearch.Certified.Graded.VerticalSexticProjection.Two
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open Bivariate Bivariate.QuadraticNorm

def cleanNormDiagonal : ZP := [676,-466752,76841184,-6587575232,363176169984,-14189001509376,415008919015680,-9407122871745024,169136222563604736,-2451284911980953600,28961387838246266880,-281103256925623910400,2252645970062216458240,-14944609808373406924800,82145900277900317491200,-373752911695450998374400,1403946328819235836723200,-4335496584770802253824000,10940990952799206899712000,-22386494103616414679040000,36766203239919538667520000,-47849809719629363281920000,48545901745506633646080000,-37577217020759837245440000,21550884538817414430720000,-8777447473966114406400000,2374540952782189363200000,-377759692065079296000000,26311620342841344000000]
def cleanNormQuotient : ZP := [9,0,3,6,4,10,9,8,4,3,0,6,9,6,3,1,9,6,3,2,7,10,5,5,4,7,5,6,7,8]
def cleanNormMultiplier : ZP := [10,3,5,8,2,6,9,9,7,4,1,1,4,7,3,7,6,4,1,7,0,4,3,10,5,2,2,9]
def cleanNormCorrection : ZP := [4,0,3,6,-1735,12068,9886,10622,28045,32696,56684,80840,103784,147073,164354,206388,246199,277692,317570,339141,356655,385342,395546,392537,399812,395589,384508,372749,381335,370287,352056,339414,347216,324335,326986,318001,328501,324357,314976,286324,286098,250761,233619,198361,184171,157572,133232,97940,85339,61711,39600,22919,16991,5457,1371,468,143,83]

theorem cleanNormDiagonal_checked :
    equalCheck 1267650600228229401496703205376 (normExpr (forms 0)) (.atom cleanNormDiagonal)=true := by decide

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
    (26311620342841344000000) (normExpr (forms 1)) (by decide) (by decide) (by decide) (by decide)
    cleanNormInverse_checked (by simp [IntegerPolyRootReplay.eval]) g d0
  exact nz (norm_read_zero g v clean _ r1)

end RKResearch.Certified.Graded.VerticalSexticProjection.Two
