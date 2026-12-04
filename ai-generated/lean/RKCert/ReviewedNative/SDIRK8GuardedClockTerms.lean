module

public import RKCert.ReviewedNative.ScalarFibreGuardedBivariate
public import RKCert.ReviewedNative.SDIRK8FifthTapElimination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two scalar clock equations directly in ten unmarked/affine original
pencil coefficients. They are valid over the physical field before any
reduction of coefficient data modulo a prime. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreClock
open IntegerPolyRootReplay.Packing GradedPathHeight.MiddlePencil ScalarFibreReduction.Guarded
variable {K : Type*} [Field K]

def source (d : CellData) (g v : K) : Fin 10→K :=
  let cell k i j a:=Bivariate.value g v (d k i j a)
  ![cell .hop false false false,cell .hop false true false,cell .hop true false false,cell .hop true false true,
    cell .hop true true false,cell .hop true true true,cell .mass false false false,cell .mass false true false,
    cell .clock false false false,cell .clock false true false]

def pair (i j k l : Fin 10) : Term 10:=.sub (.mul (.var i) (.var j)) (.mul (.var k) (.var l))
def aNum : Term 10:=.sub (.const 0) (pair 0 4 1 2)
def aDen : Term 10:=pair 0 5 1 3
def xDen : Term 10:=pair 0 7 1 6
def xNum : Term 10:=.sub xDen (pair 0 9 1 8)

theorem fourth_eq (d : CellData) (g v a : K) (fixed : ∀j,d .hop false j true=[])
    (H : FourthAbscissa d g v a) :
    a=aNum.value (source d g v)/aDen.value (source d g v):=by
  let c:=source d g v
  have z : matrixGate (modelTable d g v 0) .strict=c 0*c 4-c 1*c 2:=by
    simp only [matrixGate,detTwo,modelTable,zero_mul,add_zero]
    rfl
  have d0 : matrixGate (modelTable d g v 1) .strict-matrixGate (modelTable d g v 0) .strict=
      c 0*c 5-c 1*c 3:=by
    rw [z]
    change (_+1*Bivariate.value g v (d .hop false false true))*(_+1*_)-
      (_+1*Bivariate.value g v (d .hop false true true))*(_+1*_)-(c 0*c 4-c 1*c 2)=_
    rw [fixed,fixed]
    change (c 0+1*0)*(c 4+1*c 5)-(c 1+1*0)*(c 2+1*c 3)-(c 0*c 4-c 1*c 2)=_
    ring
  have e:=H.2
  rw [d0,z] at e
  change a=(((0:ℤ):K)-(c 0*c 4-c 1*c 2))/(c 0*c 5-c 1*c 3)
  simpa only [Int.cast_zero,zero_sub] using e

theorem fifth_eq (d : CellData) (g v x : K) (h : Fifth.den d g v*x=Fifth.num d g v) :
    xDen.value (source d g v)*x=xNum.value (source d g v):=by
  simp only [Fifth.num,Fifth.den,colCross,modelTable,zero_mul,add_zero] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreClock
