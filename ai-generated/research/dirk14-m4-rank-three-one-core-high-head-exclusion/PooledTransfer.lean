module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.PooledTransfer
open Lean.Grind
variable {R : Type} [CommRing R]

theorem reverse_pole_trace (q b w s r : R)
    (h : (-b*w)*s+q*r=0) : q*r=b*w*s := by
  calc
    _ = ((-b*w)*s+q*r)+b*w*s := by clear h; grind only
    _ = _ := by rw [h]; grind only

theorem local_pool_deviation (delta b beta u : R)
    (h : delta=b-beta) :
    delta*u-b*u= -beta*u := by rw [h]; grind only

end RKResearch.DIRK14.M4.PooledTransfer
#print axioms RKResearch.DIRK14.M4.PooledTransfer.reverse_pole_trace
#print axioms RKResearch.DIRK14.M4.PooledTransfer.local_pool_deviation

end
