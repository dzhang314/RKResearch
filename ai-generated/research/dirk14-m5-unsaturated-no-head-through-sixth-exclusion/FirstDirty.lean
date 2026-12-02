module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.FirstDirty

open Lean.Grind

theorem consecutiveDirtyReads {K : Type} [Field K]
    (u v d w : K) (hw : w ≠ 0) (hv : v-u=1)
    (h1 : u*d*w=w*w) (h2 : v*d*w*w=w*w*w) : False := by
  have h1w := congrArg (fun x : K => x*w) h1
  have hd : d*w*w=0 := by grind only
  have h3 : w*w*w=0 := by grind only
  have hi : w*w⁻¹=1 := Field.mul_inv_cancel hw
  have h4 : (w*w*w)*(w⁻¹*w⁻¹*w⁻¹)=1 := by
    calc
      _ = (w*w⁻¹)*(w*w⁻¹)*(w*w⁻¹) := by grind only
      _ = _ := by rw [hi]; grind only
  grind only

theorem firstDirtyEliminatesDiagonal {K : Type} [CommRing K]
    (r0 r1 r2 d w : K) (h0 : r0=d) (h1 : r1=d*w) (h2 : r2=d*w*w) :
    r1-w*r0=0 ∧ r2-w*r1=0 := by grind only

end RKResearch.DIRK14.M5.FirstDirty

#print axioms RKResearch.DIRK14.M5.FirstDirty.consecutiveDirtyReads
#print axioms RKResearch.DIRK14.M5.FirstDirty.firstDirtyEliminatesDiagonal
