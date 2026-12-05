module

public import RKCert.ReviewedNative.IntegerPolyRootReplay
import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section

/-! Coefficientwise integer remainder does not change a Horner
evaluation in a commutative ring in which the modulus vanishes.
The statement needs neither a field nor a prime modulus. -/
namespace RKResearch.Certified.IntegerPolyRootReplay

variable {R : Type*} [CommRing R]

theorem eval_map_emod (g : R) (m : ℤ) (hm : (m:R)=0) (p : ZP) :
    eval (p.map (fun a=>a%m)) g=eval p g := by
  induction p with
  | nil=>rfl
  | cons a p ih =>
    have h : ((a%m:ℤ):R)=(a:R) := by
      simpa only [Int.cast_add,Int.cast_mul,hm,mul_zero,add_zero] using
        congrArg (fun z:ℤ=>(z:R)) (Int.emod_add_ediv_mul a m)
    change ((a%m:ℤ):R)+g*eval (p.map (fun z=>z%m)) g=(a:R)+g*eval p g
    rw [h,ih]

end RKResearch.Certified.IntegerPolyRootReplay
