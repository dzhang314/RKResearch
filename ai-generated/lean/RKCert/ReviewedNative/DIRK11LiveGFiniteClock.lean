module

/-! Undivided marked equations used in the generic finite clock projection. -/@[expose] public section
namespace RKResearch.DIRK11LiveGFiniteClock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Genuine marked row on fourth, first ghost, adjacent new ghost;
there is no inversion of a difference in this crossing. -/
theorem second_ghost_mark (s r p q d B C T : R)
    (read : B=p+q+d)
    (comm : C=(s-1)*p+(s-r)*q)
    (marked : T=p+r^2*q+s^2*d) :
    s^2*B-T-(s+r)*C+(r-1)*(s-1)*p=0 := by
  rw [read,comm,marked]
  grind

/-- The actual two weighted rows isolate the fifth diagonal before
any inverse of its leading literal tap. -/
theorem pure_weighted_pair (a Rb Ra t d h₀ h₁ : R)
    (low : h₀=t*Rb+d*Ra)
    (high : h₁=t*Rb+d*a*Ra) :
    h₁-h₀=(a-1)*Ra*d := by rw [low,high]; grind

/-- The known-root cancellation in the first mark at the preceding ghost. -/
theorem second_ghost_remove_known_root (r p B C T d : R)
    (read : B=p+d) (comm : C=(r-1)*p)
    (marked : T=B+(r^2-1)*d) :
    r^2*B-T-(r+r)*C+(r-1)*(r-1)*p=0 := by
  rw [marked,read,comm]
  grind

end RKResearch.DIRK11LiveGFiniteClock
#print axioms RKResearch.DIRK11LiveGFiniteClock.second_ghost_mark
#print axioms RKResearch.DIRK11LiveGFiniteClock.pure_weighted_pair
#print axioms RKResearch.DIRK11LiveGFiniteClock.second_ghost_remove_known_root
