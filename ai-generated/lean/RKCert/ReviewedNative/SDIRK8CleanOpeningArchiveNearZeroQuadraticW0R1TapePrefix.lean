module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2TapePrefix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The four checked stripped H dot Q rows have exactly two
initial zero entries before the 29 retained target slots.
The D slice is already supplied by the checked r2 interface. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval shift eval_shift)

def quadraticW0R1BareH : QuadraticTimeTapes :=
  fun k=>(quadraticW0R12HQDotCheckedTape k).drop 2

theorem quadratic_w0_r1_bare_H_length (k : Fin 4) :
    (quadraticW0R1BareH k).length=29 := by
  change ((quadraticW0R12HQDotCheckedTape k).drop 2).length=29
  rw [List.length_drop,quadratic_w0_r12_hq_dot_checked_length]

theorem quadratic_w0_r1_H_split (k : Fin 4) :
    quadraticW0R12HQDotCheckedTape k=shift (quadraticW0R1BareH k) 2 := by
  fin_cases k <;> rfl

theorem quadratic_w0_r1_H_strip_read {R : Type*} [CommRing R] (t z : R) :
    quadraticTapeRead t z quadraticW0R12HQDotCheckedTape=t^2*quadraticTapeRead t z quadraticW0R1BareH := by
  have h (j : Fin 4) : eval (quadraticW0R12HQDotCheckedTape j) t=t^2*eval (quadraticW0R1BareH j) t := by
    rw [quadratic_w0_r1_H_split j,eval_shift]
  simp only [quadraticTapeRead,h]
  ring

theorem quadratic_w0_r1_H_restore {R : Type*} [CommRing R] (t z : R) :
    t*quadraticTapeRead t z quadraticW0R12HQDotCheckedTape=t^3*quadraticTapeRead t z quadraticW0R1BareH := by
  rw [quadratic_w0_r1_H_strip_read,←mul_assoc,←pow_succ']

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
