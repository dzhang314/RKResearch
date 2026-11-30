module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroInvariantOverlap

open Lean.Grind

theorem twoValueZeroMass {K : Type} [CommRing K]
    (a b u v inv : K) (guard : (a-b)*inv=1)
    (mass : u+v=0) (read : a*u+b*v=0) : u=0 ∧ v=0 := by
  have h : (a-b)*u=0 := by
    calc
      _ = (a*u+b*v)-b*(u+v) := by grind only
      _ = 0 := by rw [read,mass]; grind only
  have hu : u=0 := by
    calc
      u = ((a-b)*inv)*u := by rw [guard]; grind only
      _ = ((a-b)*u)*inv := by grind only
      _ = 0 := by rw [h]; grind only
  exact ⟨hu,by grind only⟩

theorem twoValueCleanTarget {K : Type} [CommRing K]
    (a b u v B i : K) (mass : u+v=B) (unit : B*i=1)
    (first : a*u+b*v=0) (second : a*a*u+b*b*v=0) :
    a*b=0 := by
  have h : a*b*B=0 := by
    calc
      _ = (a+b)*(a*u+b*v)-(a*a*u+b*b*v) := by rw [←mass]; grind only
      _ = 0 := by rw [first,second]; grind only
  calc
    a*b = a*b*(B*i) := by rw [unit]; grind only
    _ = (a*b*B)*i := by grind only
    _ = 0 := by rw [h]; grind only

theorem invariantProductGrade : 4+5=9 ∧ 5+5=10 := by decide

end RKResearch.DIRK14.M5GammaZeroInvariantOverlap

#print axioms RKResearch.DIRK14.M5GammaZeroInvariantOverlap.twoValueZeroMass
#print axioms RKResearch.DIRK14.M5GammaZeroInvariantOverlap.twoValueCleanTarget
#print axioms RKResearch.DIRK14.M5GammaZeroInvariantOverlap.invariantProductGrade
