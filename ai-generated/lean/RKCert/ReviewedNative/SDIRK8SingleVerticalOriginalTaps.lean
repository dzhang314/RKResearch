module

public import RKCert.ReviewedNative.SDIRK8ProjectiveOnePhysicalFeed
public import RKCert.ReviewedNative.SDIRK8ProjectiveTwoPhysicalFeed
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalSpectrum

@[expose] public section

/-! Original nine-edge order-eight tableaux: an endpoint shift equal to
the diagonal or twice it fixes both normalized opening tap rows. The
signed reverse normalization is legitimate because its third original
weight cannot vanish on either singly vertical locus. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
open GradedPathHeight ShiftedWords RearRead DelayedRatio
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem front_taps (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (k : feed (F.t/g)≠0) :
    TapReads F.frontChain.window (1:Fin s→K) g F.t := by
  have z : F.frontHead (F.spine.node 2)=0:=by
    by_contra live
    have earlier:=e.front _ (F.alone 2).1 live
    rw [(F.alone 2).2.1] at earlier
    exact (by decide : ¬3≤(2:ℕ)) earlier
  apply opening_taps F.frontChain.window ng e.live_front (F.spine.edge 1) one_ne_zero
    (h:=CubicReads.shift A g) (by change nodes A _-g*1=F.t;rw [mul_one];rfl)
    (by change nodes A _-g*1=2*F.t;rw [mul_one];exact e.front_clock)
    (F.original_front_laws o lo ng hd e).seed _ k
  rwa [F.genuine_front_head]

theorem rear_taps (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (k : feed (F.u/g)≠0) :
    TapReads F.rearChain.window b g F.u := by
  have z : F.rearHead (F.spine.node 7)=0:=by
    by_contra live
    have earlier:=(e.rear _ live).2
    rw [(F.alone 7).2.1] at earlier
    exact (by decide : ¬(7:ℕ)≤6) earlier
  apply opening_taps F.rearChain.window ng e.live_rear (F.spine.edge 7) e.live_neighbor rfl
    e.rear_clock (F.original_rear_laws o lo ng hd).seed _ k
  rwa [F.genuine_rear_head]

theorem actual_single_vertical_taps (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧ ((F.t=g ∨ F.t=2*g ∨ F.u=g ∨ F.u=2*g) →
      b (F.spine.node 7)≠0 ∧ TapReads F.frontChain.window (1:Fin s→K) g F.t ∧
      TapReads F.rearChain.window b g F.u) := by
  obtain ⟨F,h,a,b0,c,d⟩:=actual_single_vertical_spectrum o w lo ng hd walk
  have g1 : feed (g/g)≠0:=by rw [div_self ng];norm_num [feed,beta]
  have g2 : feed (2*g/g)≠0:=by rw [mul_div_cancel_right₀ _ ng];norm_num [feed,beta]
  refine ⟨F,h,?_⟩
  intro side
  have ks : feed (F.t/g)≠0 ∧ feed (F.u/g)≠0:=by
    rcases side with q|q|q|q
    · exact ⟨by rw [q];exact g1,FeedOne.feed_nonzero g _ (a q).1 (a q).2⟩
    · exact ⟨by rw [q];exact g2,FeedTwo.feed_nonzero g _ (c q).1 (c q).2⟩
    · exact ⟨FeedOne.feed_nonzero g _ (b0 q).1 (b0 q).2,by rw [q];exact g1⟩
    · exact ⟨FeedTwo.feed_nonzero g _ (d q).1 (d q).2,by rw [q];exact g2⟩
  have f:=front_taps F o lo ng hd h ks.1
  have r:=rear_taps F o lo ng hd h ks.2
  exact ⟨r.2.1,f,r⟩

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic
