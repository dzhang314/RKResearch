module

public import Init

@[expose] public section
namespace RKResearch.ERK12MinimumCoreThree

open Lean

/-- A weighted three-site row with two paid marked moments and zero
unmarked pool must have a zero first coefficient at distinct nodes. -/
theorem firstWeight {R : Type u} [Grind.CommRing R]
    (a b c x y z : R)
    (h0 : a+b+c=0) (h1 : a*x+b*y+c*z=0)
    (h2 : a*x^2+b*y^2+c*z^2=0) :
    a*(x-y)*(x-z)=0 := by
  calc
    _ = (a*x^2+b*y^2+c*z^2)-(y+z)*(a*x+b*y+c*z)+(y*z)*(a+b+c) := by
      grind only
    _ = 0 := by rw [h0,h1,h2]; grind only

theorem twoReads {R : Type u} [Grind.CommRing R]
    (a b x y : R) (h1 : a*x+b*y=0) (h2 : a*x^2+b*y^2=0) :
    a*x*(x-y)=0 ∧ b*y*(y-x)=0 := by
  constructor
  · calc
      _ = (a*x^2+b*y^2)-y*(a*x+b*y) := by grind only
      _ = 0 := by rw [h1,h2]; grind only
  · calc
      _ = (a*x^2+b*y^2)-x*(a*x+b*y) := by grind only
      _ = 0 := by rw [h1,h2]; grind only

theorem unusedDoubleRoot (features degree : Nat)
    (hf : 11≤features) (hd : degree≤12) : ¬ features+2≤degree := by omega

end RKResearch.ERK12MinimumCoreThree

#print axioms RKResearch.ERK12MinimumCoreThree.firstWeight
#print axioms RKResearch.ERK12MinimumCoreThree.twoReads
#print axioms RKResearch.ERK12MinimumCoreThree.unusedDoubleRoot
