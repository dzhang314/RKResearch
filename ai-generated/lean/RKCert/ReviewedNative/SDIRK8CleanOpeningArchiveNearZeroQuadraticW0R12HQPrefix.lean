module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockChecked
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The already paid H has one literal initial zero in each
time row. Drop it, take 31 of stock Q, and keep the time factor
outside the new dot. No coefficient arithmetic or target fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (shift eval eval_shift)

def quadraticW0R12HQLeft : Fin 3→QuadraticTimeTapes :=
  fun k j=>(quadraticW0R12HPLeft k j).drop 1

def quadraticW0R12HQFullRight : Fin 3→QuadraticTimeTapes :=
  ![quadraticW0C2StrictRemainder,quadraticW0C2MassRemainder,quadraticW0C2ClockRemainder]

def quadraticW0R12HQRight : Fin 3→QuadraticTimeTapes :=
  fun k=>quadraticTapePrefix 31 (quadraticW0R12HQFullRight k)

theorem quadratic_w0_r12_hq_left_split (k : Fin 3) (j : Fin 4) :
    quadraticW0R12HPLeft k j=shift (quadraticW0R12HQLeft k j) 1 := by
  fin_cases k <;> fin_cases j <;> rfl

theorem quadratic_w0_r12_hq_left_read {R : Type*} [CommRing R] (t z : R) (k : Fin 3) :
    quadraticTapeRead t z (quadraticW0R12HPLeft k)=
      t*quadraticTapeRead t z (quadraticW0R12HQLeft k) := by
  have h (j : Fin 4) : eval (quadraticW0R12HPLeft k j) t=
      t*eval (quadraticW0R12HQLeft k j) t := by
    rw [quadratic_w0_r12_hq_left_split k j,eval_shift,pow_one]
  simp only [quadraticTapeRead,h]
  ring

theorem quadratic_w0_r12_hq_right_read {R : Type*} [CommRing R] (t z : R) (nil : t^31=0) (k : Fin 3) :
    quadraticTapeRead t z (quadraticW0R12HQRight k)=
      quadraticTapeRead t z (quadraticW0R12HQFullRight k) :=
  quadratic_tape_prefix_read_of_nil t z 31 (quadraticW0R12HQFullRight k) nil

theorem quadratic_w0_r12_hq_unstrip_dot {R : Type*} [CommRing R] (t z : R) :
    quadraticTimeTapeDot t z quadraticW0R12HPLeft quadraticW0R12HQFullRight=
      t*quadraticTimeTapeDot t z quadraticW0R12HQLeft quadraticW0R12HQFullRight := by
  simp only [quadraticTimeTapeDot,quadratic_w0_r12_hq_left_read]
  ring

theorem quadratic_w0_r12_hq_short_dot {R : Type*} [CommRing R] (t z : R) (nil : t^31=0) :
    quadraticTimeTapeDot t z quadraticW0R12HQLeft quadraticW0R12HQRight=
      quadraticTimeTapeDot t z quadraticW0R12HQLeft quadraticW0R12HQFullRight := by
  simp only [quadraticTimeTapeDot,quadratic_w0_r12_hq_right_read t z nil]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
