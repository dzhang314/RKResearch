module

public import RKCert.ReviewedNative.SDIRK8LegendrePhysicalClocks
public import RKCert.ReviewedNative.SDIRK8OriginalLegendreDefectFactor
public import RKCert.ReviewedNative.SDIRK8SignedQuadraticTransfer

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open GradedPathHeight ShiftedWords CubicReads RearRead FrontRead DelayedRatio Opening Interpolation
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- No assumption on any other weight. In fact only the original defect at
the terminal stage must be nonzero to calibrate this reflected three-site law. -/
theorem reverse_defects (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (terminal : D2 A (F.spine.node 9)≠0) :
    feed (F.u/g)≠0 ∧ b (F.spine.node 7)≠0 ∧ ∃lam:K,lam≠0 ∧
      (∀i,b i*D2 A i=lam*signedSecond A b i) ∧
      ∀i,normalizedDefect A g (site F.rearSites i)=lam*localDefect (F.u/g) i := by
  let P:=F.rearChain.window
  let v:=F.u/g
  have t : g*v=F.u:=by dsimp [v];field_simp
  have every:=cover_full o F.width.le lo ng hd F.cover
  have sink:=top_sink F.cover every (F.alone 9).2.1
  have zero : rearShift A g (F.rearSites 0)=0:=by
    change 1-g-nodes A (F.spine.node 9)=0
    rw [(sink_data o F.width.le lo g ng hd sink).2,sub_self]
  have one : rearShift A g (F.rearSites 1)=F.u:=rfl
  have two : rearShift A g (F.rearSites 2)=2*F.u:=e.rear_clock
  have head : rawHead (reverseStep A g) (rearShift A g) b g F.u (F.rearSites 2)=0 := by
    rw [F.genuine_rear_head]
    by_contra live
    have earlier:=(e.rear _ live).2
    change F.cover.level (F.spine.node 7)≤6 at earlier
    rw [(F.alone 7).2.1] at earlier
    exact (by decide : ¬(7:ℕ)≤6) earlier
  have rd:=Frame.original_rear_defect A b g (actual_first_signed o F.width.le lo g ng hd)
  obtain ⟨lam,signed⟩:=weighted_quadratic_line o F.width.le lo ng hd sink
  have hl : lam≠0:=by
    intro zero
    have term:=signed (F.spine.node 9)
    rw [zero,zero_mul] at term
    exact mul_ne_zero F.spine.terminal terminal term
  have last : b (F.rearSites 2)≠0:=third_weight P g (rearShift A g) b hl F.spine.terminal
    (F.spine.edge 8) (F.spine.edge 7) (by rw [rd];exact signed _)
  have seed:=(F.original_rear_laws o lo ng hd).seed
  have law:=weighted_opening P ng e.live_rear one two seed head
  have k:=feed_live e.live_rear last law
  have rs:=three P g v (rearShift A g) b zero (one.trans t.symm) (by rw [t];exact two) seed
    (by rw [t];exact law)
  rw [rd] at rs
  let z:=fun i:Fin 3=>b (site F.rearSites i)
  let ds:=fun i:Fin 3=>D2 A (site F.rearSites i)
  let a:=fun i:Fin 3=>signedSecond A b (site F.rearSites i)
  have nz (i:Fin 3) : z i≠0 := by
    fin_cases i
    · exact F.spine.terminal
    · exact e.live_neighbor
    · exact last
  refine ⟨k,last,lam,hl,signed,?_⟩
  intro i
  simpa only [normalizedDefect,ds,CubicReads.D2] using
    normalized_three ng k z ds a nz (fun _=>signed _) rs.1 rs.2.1 rs.2.2 i

end RKResearch.Certified.Graded.DepthNine.Legendre
