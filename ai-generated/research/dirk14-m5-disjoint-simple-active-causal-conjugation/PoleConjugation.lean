module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.PoleConjugation

open Lean.Grind
variable {K : Type} [CommRing K]

theorem changedPivot (we wl be bl beta : K)
    (bSum : bl+be=beta) (bMoment : wl*bl+we*be=0) :
    (wl-we)*bl= -(we*beta) := by
  grind only

theorem changedPivotNonzero (we wl be bl beta : K)
    (bSum : bl+be=beta) (bMoment : wl*bl+we*be=0)
    (hn : we*beta ≠ 0) : bl ≠ 0 := by
  intro bz
  have y := changedPivot we wl be bl beta bSum bMoment
  grind only

theorem normalizedOrdinaryAndSigned
    (we wl be bl beta wlq weq f : K)
    (bMoment : wl*bl+we*be=0) (norm : f*bl=beta) :
    f*bl=beta ∧ we*be+wl*bl=0 ∧
      we*weq+wl*wlq=wl*wlq+we*weq := by
  grind only

end RKResearch.DIRK14.M5.PoleConjugation

#print axioms RKResearch.DIRK14.M5.PoleConjugation.changedPivotNonzero
#print axioms RKResearch.DIRK14.M5.PoleConjugation.normalizedOrdinaryAndSigned
