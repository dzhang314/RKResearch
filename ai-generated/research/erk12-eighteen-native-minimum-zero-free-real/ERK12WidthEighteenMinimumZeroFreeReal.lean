module
public import ERK12WidthEighteenMinimumZeroFreeLinearFull
public import ERK12NativeRealFullSmallFlagSwitch
public import ERK12NativeAnchoredOneFreeSurjection
public import ERK12NativeFixedOneFreeOpeningExit

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Polynomial RKCert.Endpoint CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ} {t : Fin 18}
variable {U : Submodule ℝ (Fin 18→ℝ)} {M : MinimumThreeUnitPlacedMasks A b t U}
variable {w : Fin 18→ℝ} {Q : ℝ[X]}

/-- With no unbegun common root at the original central cut, the
preceding measured event was either the last opening or ordinary
residual. The two distinct standard-only fixed-grid exits apply
to those actual paid primitive flags. -/
theorem actual_minimum_zero_free_central_false (P : MinimumCommonNormalizedModel M w Q)
    (strict : ∀ i j,i≤j→A i j=0) (last : LastActive b t) (prot : MinimumProtectedAligned A b t)
    (Head : MinimumLiveHead A 2 U w) (w4 : w∈zeroSpace A 4)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w Q)
    (flags : MinimumPrefixNumeratorFlags (nodes A) w (minimumEightPrefixRows M) Q)
    (zeroLoud : ∀ i∈minimumEightPrefixRows M,nodes A i=0 → w i≠0)
    (qDegree : Q.natDegree≤2) (C : MinimumLiteralCentralCuts M P.shared)
    (begun : minimumLiteralOpeningLabels M P.shared C.j.val=P.shared) : False := by
  let J := P.shared
  let O := minimumLiteralOpeningLabels M J
  let B := minimumLiteralResidualLabels M J
  let Z := minimumResidualWeight P C.j.val
  change O C.j.val=J at begun
  obtain ⟨full,⟨G⟩⟩ := actual_minimum_zero_free_linear_full P strict last prot Head w4
    marker gU rel flags zeroLoud qDegree C begun
  obtain ⟨jFresh,_,_⟩ := actual_minimum_zero_free_next_residual P strict last prot w4 flags
    zeroLoud C begun
  have o12 : C.o.val≤12 := (show C.o.val ≤ C.j.val from C.oj).trans
    ((show C.j.val ≤ C.p.val from C.jp).trans C.p12)
  have i12 : C.i.val≤12 := (show C.i.val ≤ C.o.val from C.io).trans o12
  have plateauO : O C.o.val=O C.j.val := C.plateauO
  have plateauB : B C.o.val=B C.j.val := C.plateauB
  have begunO : O C.o.val=J := plateauO.trans begun
  have prior := C.beforeCount
  have middle := C.middleCount
  change (O C.i.val).card+(B C.i.val).card=4 at prior
  change (O C.j.val).card+(B C.j.val).card=5 at middle
  have gains : (O C.i.val).card+(B C.i.val).card<(O C.o.val).card+(B C.o.val).card := by
    rw [prior,plateauO,plateauB,middle]
    decide
  have kind := actual_minimum_literal_event_step strict last prot w4 flags zeroLoud P.sharedRoots
    P.ties o12 C.firstStep gains
  change (nodes A C.i∉O C.i.val ∧ O C.o.val=insert (nodes A C.i) (O C.i.val) ∧ B C.o.val=B C.i.val) ∨
    (nodes A C.i∉B C.i.val ∧ B C.o.val=insert (nodes A C.i) (B C.i.val) ∧ O C.o.val=O C.i.val)
    at kind
  have root (x : ℝ) (xm : x∈P.grid) : originalLobattoClockD x=0 := (P.roots x).mp xm
  have x0 (x : ℝ) (xm : x∈P.grid) : x≠0 := ne_of_gt (P.interior x xm).1
  let a := nodes A C.i
  rcases kind with ⟨fresh,shape,kept⟩|⟨fresh,shape,kept⟩
  · have aJ : a∈J := by rw [←begunO,shape]; exact Finset.mem_insert_self _ _
    have singleton : J \ O C.i.val={a} := by
      ext x
      constructor
      · intro h
        obtain ⟨xJ,xo⟩ := Finset.mem_sdiff.mp h
        rw [←begunO,shape] at xJ
        exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp xJ).resolve_right xo)
      · intro h
        rw [Finset.mem_singleton.mp h]
        exact Finset.mem_sdiff.mpr ⟨aJ,fresh⟩
    rw [begun] at middle
    have budgetIn : (B C.i.val).card+1+J.card=6 := by rw [←kept,plateauB]; omega
    have budgetOut : (B C.o.val).card+2+J.card=7 := by rw [plateauB]; omega
    have equalIn : minimumResidualWeight P C.i.val=Z := by
      funext x
      change minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.i.val)).eval x=
        minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.j.val)).eval x
      rw [←kept,plateauB]
    have equalOut : minimumResidualWeight P C.o.val=Z := by
      funext x
      change minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.o.val)).eval x=
        minimumCommonCalibratedWeight P x*(finiteClockFactors (B C.j.val)).eval x
      rw [plateauB]
    have forward (f p : ℝ[X]) (fd : f.natDegree≤5) (f0 : f.eval 0=0) (pd : p.natDegree≤1)
        (read : ∀ x∈P.grid,x≠a → f.eval x=Z x*p.eval x) :
        ∃ R : ℝ[X],R.natDegree≤2 ∧ ∀ x∈P.grid,(primitive f).eval x=Z x*R.eval x := by
      have inFits (x : ℝ) (xm : x∈P.grid) (active : x∉J \ O C.i.val) :
          f.eval x=minimumResidualWeight P C.i.val x*p.eval x := by
        rw [singleton,Finset.mem_singleton] at active
        rw [equalIn]
        exact read x xm active
      obtain ⟨R,Rd,outRead⟩ := actual_minimum_normalized_scalar_transition P strict last prot
        Head w4 flags zeroLoud qDegree i12 o12 C.firstStep.le budgetIn budgetOut f p fd f0 pd inFits
      refine ⟨R,Rd,fun x xm=>?_⟩
      rw [←equalOut]
      exact outRead x xm (by
        change x∉J \ O C.o.val
        rw [begunO,Finset.sdiff_self]
        exact Finset.notMem_empty _)
    obtain ⟨f,p,fd,f0,pd,pay,reads⟩ := anchored_one_free_opening_pays_weight_preimage
      P.grid P.five x0 (P.sharedSubset aJ) Z full forward
    exact fixed_one_free_opening_followed_by_small_flag_false P.grid P.five root
      (P.sharedSubset aJ) full G fd f0 pd pay reads
  · have beganBefore : O C.i.val=J := kept.symm.trans begunO
    rw [beganBefore] at prior
    have budget : (B C.i.val).card+2+J.card=6 := by omega
    have shapeJ : B C.j.val=insert a (B C.i.val) := by rw [←plateauB]; exact shape
    have evolve := minimum_residual_weight_after_insert P fresh shapeJ
    have alive (x : ℝ) (xm : x∈P.grid) : minimumResidualWeight P C.i.val x≠0 := by
      intro zero
      have liveZ := full x xm
      change minimumResidualWeight P C.j.val x≠0 at liveZ
      exact liveZ (by rw [evolve]; change (x-a)*minimumResidualWeight P C.i.val x=0; rw [zero,mul_zero])
    have forward := actual_minimum_all_begun_residual_flag P strict last prot Head w4 flags zeroLoud
      qDegree i12 o12 C.firstStep.le beganBefore fresh shape kept budget
    obtain ⟨F⟩ := anchored_grid_forward_gives_derivative_family P.grid P.five x0
      (minimumResidualWeight P C.i.val) a 2 P.grid (fun _ h=>h) (by rw [P.five]; decide) alive forward
    have seen : a∈B C.j.val := by rw [shapeJ]; exact Finset.mem_insert_self _ _
    have distinct : nodes A C.j≠a := fun eq=>jFresh (eq.symm ▸ seen)
    change AnchoredDerivativeFamily P.grid (nodes A C.j) (minimumResidualWeight P C.j.val) 1 at G
    rw [evolve] at G
    exact real_fixed_full_small_flag_switch_false P.five P.roots distinct alive F G

#print axioms actual_minimum_zero_free_central_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
