module
public import ERK12WidthEighteenMinimumLiteralClockEventAdapter
public import ERKNativeCommonCentralEventGeometry

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
variable {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}

/-- The native central flags on the true minimum prefix: coverage
4→5→6 of the physical exterior reads, with a possibly longer
plateau in original stage order between the tested rows. -/
structure MinimumLiteralCentralCuts (M : MinimumThreeUnitPlacedMasks A b t U)
    (J : Finset ℝ) where
  i : Fin 18
  o : Fin 18
  j : Fin 18
  p : Fin 18
  io : i≤o
  oj : o≤j
  jp : j≤p
  p12 : p.val≤12
  firstStep : o.val=i.val+1
  secondStep : p.val=j.val+1
  beforeCount : (minimumLiteralOpeningLabels M J i.val).card+
    (minimumLiteralResidualLabels M J i.val).card=4
  middleCount : (minimumLiteralOpeningLabels M J j.val).card+
    (minimumLiteralResidualLabels M J j.val).card=5
  afterCount : (minimumLiteralOpeningLabels M J p.val).card+
    (minimumLiteralResidualLabels M J p.val).card=6
  plateauO : minimumLiteralOpeningLabels M J o.val=minimumLiteralOpeningLabels M J j.val
  plateauB : minimumLiteralResidualLabels M J o.val=minimumLiteralResidualLabels M J j.val

/-- Select the actual fourth, fifth, and sixth event flags using
only the measured original exterior count. This does not impose
chronological order on different real root labels. -/
theorem actual_minimum_literal_central_cuts
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    {w : Fin 18→ℝ} (w4 : w∈zeroSpace A 4)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {Q : ℝ[X]} (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (J : Finset ℝ) (common : ∀ x : ℝ,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    {z : ℝ→ℝ} (ties : ∀ a∈J,Nonempty (MinimumCommonLiteralTie M w Q a (z a)))
    (eight : (minimumLiteralOpeningLabels M J 12).card+
      (minimumLiteralResidualLabels M J 12).card=8) :
    Nonempty (MinimumLiteralCentralCuts M J) := by
  let c := nodes A
  let O := clockBlockEventSet c U (commonOpeningFeature J w)
  let B := clockBlockEventSet c U (commonResidualFeature J w z (minimumCoprimeNumeratorFeature Q w))
  have aliases (n : ℕ) (room : n≤12) :
      O n=minimumLiteralOpeningLabels M J n ∧ B n=minimumLiteralResidualLabels M J n :=
    actual_minimum_literal_clock_event_sets strict last prot w4 flags zeroLoud common ties room
  have total : (O 12).card+(B 12).card=8 := by
    rw [(aliases 12 le_rfl).1,(aliases 12 le_rfl).2]
    exact eight
  have ties' : ActualCommonFirstTies c U J w z := minimum_literal_ties_as_common_first_ties ties
  let cut : Fin 18 := 12
  obtain ⟨i,o,j,p,io,oj,jp,pc,step,leap,ni,no,nj,np,op,bp⟩ :=
    literal_two_clock_central_transitions (c:=c) (U:=U) (v:=commonOpeningFeature J w)
      (w:=commonResidualFeature J w z (minimumCoprimeNumeratorFeature Q w)) cut 2
      (fun i _=>common_two_clock_events_no_double_jump ties' (minimumCoprimeNumeratorFeature Q w) i)
      (show 2+4≤(O 12).card+(B 12).card by omega)
  have pi : p.val≤12 := pc
  have ji : j.val≤12 := (show j.val ≤ p.val from jp).trans pi
  have oi : o.val≤12 := (show o.val ≤ j.val from oj).trans ji
  have ii : i.val≤12 := (show i.val ≤ o.val from io).trans oi
  change (O i.val).card+(B i.val).card=4 at ni
  change (O j.val).card+(B j.val).card=5 at nj
  change (O p.val).card+(B p.val).card=6 at np
  change O o.val=O j.val at op
  change B o.val=B j.val at bp
  rw [(aliases _ ii).1,(aliases _ ii).2] at ni
  rw [(aliases _ ji).1,(aliases _ ji).2] at nj
  rw [(aliases _ pi).1,(aliases _ pi).2] at np
  rw [(aliases _ oi).1,(aliases _ ji).1] at op
  rw [(aliases _ oi).2,(aliases _ ji).2] at bp
  exact ⟨⟨i,o,j,p,io,oj,jp,pi,step,leap,ni,nj,np,op,bp⟩⟩

#print axioms actual_minimum_literal_central_cuts

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
