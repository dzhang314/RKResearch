module

public import RKCert.ReviewedNative.DIRK11RealMassGuard

@[expose] public section

/-! Independently replayable closed sign ledger for the literal
mass boxes. The seventh pure weight is at physical origin and
is not one of the six support units required by MassLive. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def boxSign (b : Option QB) : ℤ :=
  match b with
  | none => 0
  | some q => if 0<q.lo then 1 else if q.hi<0 then -1 else 0

theorem replay_pure_signs :
    List.ofFn (fun i : Fin 7 => boxSign (enclosure baseBoxes (weightTerm pureTerms i)))=
      [1,1,1,1,1,1,1] := by decide +kernel

theorem replay_ghost_signs :
    List.ofFn (fun i : Fin 5 => boxSign (enclosure fullBoxes
      (ghostTerm ⟨i.val,i.isLt.trans (by decide : 5<6)⟩)))=
      [-1,-1,-1,1,-1] := by decide +kernel

end RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval.replay_pure_signs
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.Physical13.MassInterval.replay_ghost_signs
