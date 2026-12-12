module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MomentBankWindow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38GPower7
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Point the generic moment read at the exact five-slot
candidate. The degree-three rear bank uses the same d² as V. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)

variable {R : Type*} [CommRing R]

def i38FiveRearPowers : Fin 4→A01Scaled :=
  let s:=i38ScaleSquareModel
  let t:=a01ScaledMul s s
  ![a01ScaledCast 1,s,t,a01ScaledMul t s]

theorem i38_five_rear_powers_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (r : Fin 4) :
    a01UnitRead a u w (i38FiveRearPowers r)=((centerOneI38ScaleRead a u w)^2)^r.val := by
  have h : a01UnitRead a u w i38ScaleSquareModel=(centerOneI38ScaleRead a u w)^2 := by
    change a01UnitRead a u w (a01ScaledMul centerOneI38ScaleCandidate centerOneI38ScaleCandidate)=
      (a01UnitRead a u w centerOneI38ScaleCandidate)^2
    rw [a01_unit_read_mul a u w inverse clean cubic,pow_two]
  fin_cases r <;> simp [i38FiveRearPowers,a01_unit_read_cast,
    a01_unit_read_mul a u w inverse clean cubic,h] <;> ring

def i38FiveMomentModel (kind : MomentSlot) (wf wr j k : Bool) : A01Window :=
  i38MomentBankWindow i38FiveGPowerBank i38FiveRearPowers kind wf wr j k

theorem i38_five_moment_model_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (kind : MomentSlot) (wf wr j k : Bool) :
    let G:=centerOneI38FiveDiagonal a u w
    let d:=centerOneI38ScaleRead a u w
    A01WindowFits a u w 5 (i38FiveMomentModel kind wf wr j k)
      (a01PairTable G (historicalWord kind) (i38StockLeg G (C u) wf)
        (i38StockLeg G (1+C (d^2)*X) wr) j k) := by
  exact i38_moment_bank_window_fits a u w inverse clean cubic
    (centerOneI38FiveDiagonal a u w) ((centerOneI38ScaleRead a u w)^2)
    i38FiveGPowerBank i38FiveRearPowers 5 (i38_five_G_power_bank_fits a u w inverse clean cubic)
    (i38_five_rear_powers_read a u w inverse clean cubic) kind wf wr j k

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
