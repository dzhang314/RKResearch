module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5ZeroPoolFullFourth

open Lean.Grind

variable {R : Type} [CommRing R]

theorem singleHeadShadow (x a omega g p B F : R)
    (h : g=(x-a)*omega) (f : F=omega-p*B) :
    (x-a)*(F+p*B)=g := by
  have hf:=congrArg (fun z : R => (x-a)*z) f
  grind only

theorem sameLeakMultiplier (x a : R) :
    x*x*x-x*x*(x-a)=a*x*x := by grind only

theorem chronologyGrade :
    (4:Nat)+4=8 ∧ 5+2=7 ∧ 6+2=8 ∧ 4+3=7 ∧ 7+1=8 ∧
    7-2=5 ∧ 5>4 ∧ 6>4 := by decide

end RKResearch.DIRK14.M5ZeroPoolFullFourth

#print axioms RKResearch.DIRK14.M5ZeroPoolFullFourth.singleHeadShadow
#print axioms RKResearch.DIRK14.M5ZeroPoolFullFourth.sameLeakMultiplier
