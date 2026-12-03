module

public import RKCert.ReviewedNative.QuadraticPackedRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.QuadraticPackedRead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

/-- Align rational coordinates at their least common denominator before
a long Horner or inner-product sum. The numerators remain exact Z[X]
circuits, not residue guesses or machine integers. -/
def together (x y : Form) : Form:=
  let n:=Nat.lcm x.n y.n
  let a:ℤ:=(n/x.n:ℕ)
  let b:ℤ:=(n/y.n:ℕ)
  ⟨n,.plus (.coeff a x.a) (.coeff b y.a),.plus (.coeff a x.b) (.coeff b y.b),Nat.lcm_pos x.pos y.pos⟩

variable {K : Type*} [Field K] [CharZero K]
theorem together_val (x y : Form) (g z : K) :
    val (together x y) g z=val x g z+val y g z := by
  let n:=Nat.lcm x.n y.n
  have h0 : 0<n:=Nat.lcm_pos x.pos y.pos
  have nz : (n:K)≠0:=Nat.cast_ne_zero.mpr (Nat.ne_of_gt h0)
  have hx : ((n/x.n:ℕ):K)*(x.n:K)=(n:K):=by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left x.n y.n)
  have hy : ((n/y.n:ℕ):K)*(y.n:K)=(n:K):=by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right x.n y.n)
  change (((((n/x.n:ℕ):ℤ):K)*read g x.a+(((n/y.n:ℕ):ℤ):K)*read g y.a)+z*
    ((((n/x.n:ℕ):ℤ):K)*read g x.b+(((n/y.n:ℕ):ℤ):K)*read g y.b))/(n:K)=_
  simp only [Int.cast_natCast,val]
  field_simp [nz,den_nz (K:=K) x,den_nz (K:=K) y]
  linear_combination (read g x.a+z*read g x.b)*(y.n:K)*hx+
    (read g y.a+z*read g y.b)*(x.n:K)*hy

end RKResearch.Certified.QuadraticPackedRead
