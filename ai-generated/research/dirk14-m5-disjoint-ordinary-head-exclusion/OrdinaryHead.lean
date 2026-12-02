module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OrdinaryHead

open Lean.Grind

variable {K : Type} [CommRing K]

theorem genuineRead (normal bRead uRead qRead inv : K)
    (h : bRead=uRead+normal*qRead) (paid : bRead=0) (core : uRead=0)
    (unit : inv*normal=1) : qRead=0 := by
  have prod : normal*qRead=0 := by grind only
  have clear := congrArg (fun x : K => inv*x) prod
  grind only

theorem highestThree (p inv a b m10 m11 m12 : K)
    (unit : inv*p=1) (h10 : p*m10=0)
    (h11 : p*m11+a*m10=0)
    (h12 : p*m12+a*m11+b*m10=0) :
    m10=0 ∧ m11=0 ∧ m12=0 := by
  have c10 := congrArg (fun z : K => inv*z) h10
  have m10z : m10=0 := by grind only
  rw [m10z] at h11
  have c11 := congrArg (fun z : K => inv*z) h11
  have m11z : m11=0 := by grind only
  rw [m10z,m11z] at h12
  have c12 := congrArg (fun z : K => inv*z) h12
  have m12z : m12=0 := by grind only
  exact ⟨m10z,m11z,m12z⟩

theorem tooManyClasses (r head clean : Nat)
    (degreeUpper : r≤5) (signedSupport : r+9≤head)
    (cleanSupport : 8-r≤clean) (traceRank : head+clean+1≤17) :
    False := by omega

end RKResearch.DIRK14.M5.OrdinaryHead

#print axioms RKResearch.DIRK14.M5.OrdinaryHead.genuineRead
#print axioms RKResearch.DIRK14.M5.OrdinaryHead.highestThree
#print axioms RKResearch.DIRK14.M5.OrdinaryHead.tooManyClasses
