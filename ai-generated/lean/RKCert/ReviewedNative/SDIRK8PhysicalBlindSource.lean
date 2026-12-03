module

public import RKCert.ReviewedNative.SDIRK8BilateralBlindSigned

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bank Bilateral CubicReads FrontRead RearRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

/-- A zero signed opening parameter forces the literal source output
to vanish. No division by either the source weight or a transport
scalar is performed; no hypothesis about detection is required. -/
theorem signed_zero_forces_source_silent (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {j : Fin (s+1)} (only : OnlyTo A F.t j) (silent : headBeta g (1-g-nodes A j)=0) : b F.z=0 := by
  obtain ⟨m,ok,_,_⟩:=frame_model F o w low nz hd
  have sink:=top_sink F.D (cover_full o w low nz hd F.D) F.sink.2.1
  obtain ⟨s,a,k⟩:=F.true_opening o w low nz hd short
  have window:=(forwardProfile short).front_window s a k.1 k.2.1
  obtain ⟨hz,hu,hv,_,_⟩:=true_twin_opening short s a F.distinct k.1 k.2.1
  obtain ⟨B,law⟩:=scale_exists o w low nz hd
  have z:=(window_scale window nz law hz hu hv).1
  have diff : 1-g-nodes A F.z≠0:=by
    intro h
    apply half_guard ok
    change nodes A F.z-g*1=0 at hz
    linear_combination h+hz
  have r:=actual_signed_beta o w low g nz hd sink only
  rw [silent,zero_smul] at r
  have t:=congrFun r F.z
  change g^2*((1-g-nodes A F.z)*signedSecond A b F.z)=0 at t
  have zz:=(mul_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (pow_ne_zero 2 nz))).resolve_left diff
  obtain ⟨a,ad⟩:=weighted_quadratic_line o w low nz hd sink
  have v:=ad F.z
  rw [zz,mul_zero,z] at v
  exact (mul_eq_zero.mp v).resolve_right (pow_ne_zero _ nz)

/-- Actual width-ten/depth-seven classification of the undetected
branch over a characteristic-zero field. The signed scale assertions
refer to both *individual* original upper neighbors. -/
theorem physical_blind_source {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
    (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular) (g : K) (nz : g≠0)
    (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) (off : ∀ i,b i*D2 A i=0) :
    ∃ F : Frame A b g,BlindHead F ∧ D2 A=g^2 • Pi.single F.z (1:K) ∧ b F.z=0 ∧
      Pi.single F.z (1:K)∈zeroSpace A 2 ∧ (∀ v,cleanTest A 2 v → v F.z=0) ∧
      (∀ i,nodes A i=1-g → i=F.t) ∧
      headBeta g (1-g-nodes A F.p)≠0 ∧ headBeta g (1-g-nodes A F.q)≠0 := by
  obtain ⟨F⟩:=physical_frame o w low g nz hd short
  obtain ⟨z,bz,pure,h⟩:=original_source_only F o w low nz hd short off
  have all:=cover_full o w low nz hd F.D
  exact ⟨F,blind_head F o w low nz hd short off,z,bz,pure,h,
    (fun _=>blind_sink_clock_unique F o w low nz hd short off),
    blind_signed_scale_live F o w low nz hd short off (before_top_only o w low nz hd F.D all F.sink F.at6.left.2),
    blind_signed_scale_live F o w low nz hd short off (before_top_only o w low nz hd F.D all F.sink F.at6.right.2)⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
