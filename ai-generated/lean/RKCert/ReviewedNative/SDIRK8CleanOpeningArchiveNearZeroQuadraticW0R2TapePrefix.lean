module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearIngress
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact three-slot low zero padding in the two paid W=0
dot tapes. The 29-slot inputs are drop 3 after taking no more
than 32. Divisibility comes from the lists, not cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval shift eval_shift)

def quadraticR2DropThree (p : QuadraticTimeTapes) : QuadraticTimeTapes :=
  fun j=>(p j).drop 3

def quadraticW0R2BareD : QuadraticTimeTapes :=
  quadraticR2DropThree (quadraticTapePrefix 32 quadraticW0R0DotCheckedTape)

def quadraticW0R2BareHP : QuadraticTimeTapes :=
  quadraticR2DropThree quadraticW0R12HPDotCheckedTape

theorem quadratic_w0_r2_bare_D_length (j : Fin 4) :
    (quadraticW0R2BareD j).length=29 := by
  change (((quadraticW0R0DotCheckedTape j).take 32).drop 3).length=29
  rw [List.length_drop,List.length_take,quadratic_w0_r0_dot_length]
  rfl

theorem quadratic_w0_r2_bare_HP_length (j : Fin 4) :
    (quadraticW0R2BareHP j).length=29 := by
  rw [quadraticW0R2BareHP,quadraticR2DropThree,List.length_drop,quadratic_w0_r12_hp_dot_checked_length]

theorem quadratic_w0_r2_D_split (j : Fin 4) :
    quadraticTapePrefix 32 quadraticW0R0DotCheckedTape j=shift (quadraticW0R2BareD j) 3 := by
  fin_cases j <;> rfl

theorem quadratic_w0_r2_HP_split (j : Fin 4) :
    quadraticW0R12HPDotCheckedTape j=shift (quadraticW0R2BareHP j) 3 := by
  fin_cases j <;> rfl

private theorem quadratic_r2_restore_three {R : Type*} [CommRing R] (t z : R)
    (p q : QuadraticTimeTapes) (split : ∀ j : Fin 4,p j=shift (q j) 3) :
    quadraticTapeRead t z p=t^3*quadraticTapeRead t z q := by
  have h (j : Fin 4) : eval (p j) t=t^3*eval (q j) t := by rw [split j,eval_shift]
  simp only [quadraticTapeRead,h]
  ring

theorem quadratic_w0_r2_D_restore {R : Type*} [CommRing R] (t z : R) (nil : t^32=0) :
    quadraticTapeRead t z quadraticW0R0DotCheckedTape=
      t^3*quadraticTapeRead t z quadraticW0R2BareD :=
  (quadratic_tape_prefix_read_of_nil t z 32 quadraticW0R0DotCheckedTape nil).symm.trans
    (quadratic_r2_restore_three t z _ _ quadratic_w0_r2_D_split)

theorem quadratic_w0_r2_HP_restore {R : Type*} [CommRing R] (t z : R) :
    quadraticTapeRead t z quadraticW0R12HPDotCheckedTape=
      t^3*quadraticTapeRead t z quadraticW0R2BareHP :=
  quadratic_r2_restore_three t z _ _ quadratic_w0_r2_HP_split

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
