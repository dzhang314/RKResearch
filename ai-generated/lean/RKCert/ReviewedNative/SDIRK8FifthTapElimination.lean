module

public import RKCert.ReviewedNative.SDIRK8FourthTapClockGate
public import RKCert.ReviewedNative.GradedTwoClockCofactors
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Eliminate the two middle parameters in the fifth-row determinant.
The first strict/mass/clock rows have no regular mark, so the local
fifth abscissa has a presentation independent of the local fourth. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
open GradedPathHeight.MiddlePencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing Bivariate GridCircuit
open DelayedRatio DelayedRatio.FourthTaps
variable {K : Type*} [Field K]

def den (d : CellData) (g v : K) :=
  colCross (modelTable d g v 0 .hop) (modelTable d g v 0 .mass)
def num (d : CellData) (g v : K) :=
  den d g v-colCross (modelTable d g v 0 .hop) (modelTable d g v 0 .clock)

def gateValue (d : CellData) (g v a x : K) :=
  -(modelTable d g v a .hop true false)*clockGate g v x+
    6*beta v*feed v*(modelTable d g v 0 .hop false false)*(x-a)

def cleared (d : CellData) (g v a : K) :=
  -(modelTable d g v a .hop true false)*
    (Bivariate.value g v fourthGateAtZero*den d g v+Bivariate.value g v fourthGateSlope*num d g v)+
    6*beta v*feed v*(modelTable d g v 0 .hop false false)*(num d g v-a*den d g v)

def eliminated (d : CellData) (g v : K) :=
  modelDet d .hop g v 1*cleared d g v 0-modelDet d .hop g v 0*cleared d g v 1

theorem present (d : CellData) (g v a x : K) (clock : den d g v*x=num d g v) :
    cleared d g v a=den d g v*gateValue d g v a x:=by
  unfold cleared gateValue
  rw [←clock,fourthGate_polynomial]
  ring

theorem affine (d : CellData) (g v a : K) :
    cleared d g v a=cleared d g v 0+a*(cleared d g v 1-cleared d g v 0):=by
  simp only [cleared,modelTable]
  ring

theorem at_actual_clock (d : CellData) (g v a x : K) (fourth : FourthAbscissa d g v a)
    (clock : den d g v*x=num d g v) (live : eliminated d g v ≠ 0) : gateValue d g v a x ≠ 0:=by
  change modelDet d .hop g v 1-modelDet d .hop g v 0≠0 ∧
    a= -modelDet d .hop g v 0/(modelDet d .hop g v 1-modelDet d .hop g v 0) at fourth
  have f:=(eq_div_iff fourth.1).mp fourth.2
  intro dead
  have p:=present d g v a x clock
  rw [dead,mul_zero] at p
  rw [affine] at p
  apply live
  unfold eliminated
  linear_combination (modelDet d .hop g v 1-modelDet d .hop g v 0)*p-
    (cleared d g v 1-cleared d g v 0)*f

def factor : Outer := [.atom [-12],.atom [-18],.atom [48],.atom [36],.atom [-36],.atom [6]]
theorem factor_read (g v : K) : Bivariate.value g v factor=6*beta v*feed v:=by
  simp [factor,Bivariate.value,Packing.read,IntegerPolyRootReplay.eval,beta,feed]
  ring

def firstRowCross (d : CellData) (k : Kind) : Circuit :=
  .minus (.times (endCircuit d false .hop false false) (endCircuit d false k false true))
    (.times (endCircuit d false .hop false true) (endCircuit d false k false false))
def numCircuit (d : CellData) : Circuit := .minus (firstRowCross d .mass) (firstRowCross d .clock)
def clearedCircuit (d : CellData) (b : Bool) : Circuit :=
  let dh:=firstRowCross d .mass
  let nh:=numCircuit d
  .minus (.times (.times (.atom factor) (endCircuit d false .hop false false))
      (if b then .minus nh dh else nh))
    (.times (endCircuit d b .hop true false) (.plus (.times (.atom fourthGateAtZero) dh)
      (.times (.atom fourthGateSlope) nh)))
def eliminatedCircuit (d : CellData) : Circuit :=
  .minus (.times (detCircuit d true .hop) (clearedCircuit d false))
    (.times (detCircuit d false .hop) (clearedCircuit d true))

theorem end_cell (d : CellData) (g v : K) (b : Bool) (k : Kind) (i j : Bool) :
    atPoint g v (endCircuit d b k i j)=modelTable d g v (if b then 1 else 0) k i j:=by
  cases b <;> simp [endCircuit,modelTable,atPoint]
theorem firstRowCross_read (d : CellData) (k : Kind) (g v : K) :
    atPoint g v (firstRowCross d k)=colCross (modelTable d g v 0 .hop) (modelTable d g v 0 k):=by
  simp only [firstRowCross,atPoint,end_cell,colCross,Bool.false_eq_true,ite_false]
theorem numCircuit_read (d : CellData) (g v : K) : atPoint g v (numCircuit d)=num d g v:=by
  simp only [numCircuit,atPoint,firstRowCross_read,num,den]
theorem clearedCircuit_read (d : CellData) (g v : K) (b : Bool) :
    atPoint g v (clearedCircuit d b)=cleared d g v (if b then 1 else 0):=by
  cases b <;>
    simp only [clearedCircuit,atPoint,firstRowCross_read,numCircuit_read,end_cell,factor_read,cleared,
      den,Bool.false_eq_true,ite_false,ite_true] <;> ring
theorem eliminatedCircuit_read (d : CellData) (g v : K) :
    atPoint g v (eliminatedCircuit d)=eliminated d g v:=by
  simp only [eliminatedCircuit,atPoint,detCircuit_read,clearedCircuit_read,eliminated,Bool.false_eq_true,
    ite_false,ite_true]

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
