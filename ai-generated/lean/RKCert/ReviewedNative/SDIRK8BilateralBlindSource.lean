module

public import RKCert.ReviewedNative.SDIRK8BilateralBlindScale

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bank Bilateral
open CubicReads FrontRead RearRead
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

omit [CharZero K] in
theorem frame_sites (F : Frame A b g) {i : Fin (s+1)} (a : F.D.active i) :
    i=F.z ∨ i=F.u ∨ i=F.v ∨ i=F.two ∨ i=F.three ∨ i=F.four ∨ i=F.five ∨ i=F.p ∨ i=F.q ∨ i=F.t := by
  have lim:=F.D.bound i a
  have out : F.D.level i=0 ∨ F.D.level i=1 ∨ F.D.level i=2 ∨ F.D.level i=3 ∨ F.D.level i=4 ∨
      F.D.level i=5 ∨ F.D.level i=6 ∨ F.D.level i=7:=by omega
  rcases out with h|h|h|h|h|h|h|h
  · exact Or.inl (F.source.2.2 _ a h)
  · rcases F.first.cover _ a h with v|v <;> tauto
  · have v:=F.at2.2.2 _ a h;tauto
  · have v:=F.at3.2.2 _ a h;tauto
  · have v:=F.at4.2.2 _ a h;tauto
  · have v:=F.at5.2.2 _ a h;tauto
  · rcases F.at6.cover _ a h with v|v <;> tauto
  · have v:=F.sink.2.2 _ a h;tauto

structure BlindHead (F : Frame A b g) : Prop where
  scale : Scale A g 0
  source : D2 A F.z=g^2
  center : shift A g F.z=0
  left : D2 A F.u=0
  right : D2 A F.v=0
  donor1 : donorP g (shift A g F.u)=0
  donor2 : donorP g (shift A g F.v)=0

theorem blind_head (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) : BlindHead F := by
  obtain ⟨B,law⟩:=scale_exists o w low nz hd
  rw [blind_scale_zero F o w low nz hd short off law] at law
  obtain ⟨src,pair,site⟩:=F.true_opening o w low nz hd short
  let D:=forwardProfile short
  have W:=D.front_window src pair site.1 site.2.1
  obtain ⟨hz,hu,hv,_,_⟩:=true_twin_opening short src pair F.distinct site.1 site.2.1
  obtain ⟨zz,ua,va⟩:=window_scale W nz law hz hu hv
  have poly {i} (clean : D2 A i=0) (stop : hop A g (shift A g) i=0) : donorP g (shift A g i)=0:=by
    have e:=shifted_defect A g i
    change D2 A i=g^2+2*g*shift A g i+2*hop A g (shift A g) i-(shift A g i)^2 at e
    rw [clean,stop,mul_zero,add_zero] at e
    unfold donorP
    linear_combination e
  exact ⟨law,zz,hz,ua,va,poly ua (by rw [W.left,hz,mul_zero]),poly va (by rw [W.right,hz,mul_zero])⟩

/-- On the undetected branch every individual quadratic defect is zero
except the source, where it is exactly g² in doubled normalization. -/
theorem original_source_only (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) :
    D2 A=g^2 • Pi.single F.z (1:K) ∧ b F.z=0 ∧ Pi.single F.z (1:K)∈zeroSpace A 2 ∧
      ∀ v,cleanTest A 2 v → v F.z=0 := by
  have H:=blind_head F o w low nz hd short off
  have m:=middle_avoids F o w low nz hd
  have all:=cover_full o w low nz hd F.D
  have term:=top_sink F.D all F.sink.2.1
  have left:=(neighbor_live o w low g nz hd term (before_top_only o w low nz hd F.D all F.sink F.at6.left.2)).2
  have right:=(neighbor_live o w low g nz hd term (before_top_only o w low nz hd F.D all F.sink F.at6.right.2)).2
  have clean {i} (h : nodes A i≠g) : D2 A i=0:=by
    apply clean_of_zero_scale H.scale nz
    simpa only [shift,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sub_ne_zero] using h
  have out {i} (live : b i≠0) : D2 A i=0:=(mul_eq_zero.mp (off i)).resolve_left live
  have v : D2 A=g^2 • Pi.single F.z (1:K):=by
    funext i
    by_cases eq : i=F.z
    · rw [eq];simpa only [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] using H.source
    have zi : D2 A i=0:=by
      rcases frame_sites F (all i) with h|h|h|h|h|h|h|h|h|h
      · exact (eq h).elim
      · exact h ▸ H.left
      · exact h ▸ H.right
      · exact h ▸ clean m.xg
      · exact h ▸ clean m.zg
      · exact h ▸ clean m.vg
      · exact h ▸ clean m.yg
      · exact h ▸ out left
      · exact h ▸ out right
      · exact h ▸ out (sink_data o w low g nz hd term).1
    simpa only [Pi.smul_apply,Pi.single_eq_of_ne eq,smul_eq_mul,mul_zero] using zi
  obtain ⟨pure,silent⟩:=FiveFortyTwo.single_clean_rows nz v
  exact ⟨v,silent b (clean_seed o (by decide)),pure,silent⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
