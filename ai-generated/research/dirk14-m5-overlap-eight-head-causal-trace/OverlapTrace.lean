module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OverlapTrace

open Lean.Grind
variable {K : Type} [CommRing K]

theorem outsideMoments
    (we wl be bl beta qe ql q qw : K)
    (bMass : be+bl=beta) (qMass : qe+ql=q)
    (bHead : we*be+wl*bl=0) (qHead : we*qe+wl*ql=qw) :
    (wl-we)*bl= -(we*beta) ∧ (wl-we)*ql=qw-we*q := by
  constructor <;> grind only

theorem maskMoments
    (wm we wl bm be bl beta qm qe ql q qw : K)
    (bMask : bm+bl=0) (qMask : qm+ql=0)
    (bMass : bm+be+bl=beta) (qMass : qm+qe+ql=q)
    (bHead : wm*bm+we*be+wl*bl=0)
    (qHead : wm*qm+we*qe+wl*ql=qw) :
    be=beta ∧ qe=q ∧
    (wl-wm)*bl= -(we*beta) ∧ (wl-wm)*ql=qw-we*q := by
  constructor
  · grind only
  · constructor
    · grind only
    · constructor <;> grind only

theorem weightedCoordinate
    (gap we bl beta ql q qw : K)
    (b : gap*bl= -(we*beta)) (h : gap*ql=qw-we*q) :
    beta*ql*we=bl*(we*q-qw) := by
  grind only

end RKResearch.DIRK14.M5.OverlapTrace

#print axioms RKResearch.DIRK14.M5.OverlapTrace.outsideMoments
#print axioms RKResearch.DIRK14.M5.OverlapTrace.maskMoments
#print axioms RKResearch.DIRK14.M5.OverlapTrace.weightedCoordinate
