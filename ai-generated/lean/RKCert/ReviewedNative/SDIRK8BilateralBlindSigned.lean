module

public import RKCert.ReviewedNative.SDIRK8BilateralBlindSource

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bank Bilateral CubicReads FrontRead RearRead
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

theorem blind_iff_zero_scale (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    (∀ i,b i*D2 A i=0) ↔ Scale A g 0 := by
  constructor
  · intro off
    obtain ⟨B,law⟩:=scale_exists o w low nz hd
    rwa [blind_scale_zero F o w low nz hd short off law] at law
  · intro law
    obtain ⟨m,ok,_,_⟩:=frame_model F o w low nz hd
    have sink:=top_sink F.D (cover_full o w low nz hd F.D) F.sink.2.1
    obtain ⟨bl,cl⟩:=sink_data o w low g nz hd sink
    have h : shift A g F.t≠0:=by
      change nodes A F.t-g*1≠0
      rw [cl,mul_one]
      exact sub_ne_zero.mpr (half_guard ok)
    have clean:=clean_of_zero_scale law nz h
    obtain ⟨a,fit⟩:=weighted_quadratic_line o w low nz hd sink
    have endp:=(second_at_sink (b:=b) sink g (hd _) cl).trans_ne (mul_ne_zero (pow_ne_zero 2 nz) bl)
    have z:=fit F.t
    rw [clean,mul_zero] at z
    have p:=(mul_eq_zero.mp z.symm).resolve_right endp
    intro i
    rw [fit,p,zero_mul]

theorem blind_sink_clock_unique (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) {i : Fin (s+1)} (same : nodes A i=1-g) : i=F.t := by
  have all:=cover_full o w low nz hd F.D
  have term:=top_sink F.D all F.sink.2.1
  have L:=before_top_only o w low nz hd F.D all F.sink F.at6.left.2
  have R:=before_top_only o w low nz hd F.D all F.sink F.at6.right.2
  have rear {j} (a : OnlyTo A F.t j) : nodes A j≠1-g:=by
    intro hit
    exact (neighbor_live o w low g nz hd term a).1 (sub_eq_zero.mpr hit.symm)
  have H:=blind_head F o w low nz hd short off
  obtain ⟨m,ok,_,_⟩:=frame_model F o w low nz hd
  have start : nodes A F.z≠1-g:=by
    intro hit
    apply half_guard ok
    have t:=H.center
    change nodes A F.z-g*1=0 at t
    linear_combination t-hit
  have head {j} (q : donorP g (shift A g j)=0) : nodes A j≠1-g:=by
    intro hit
    have k : shift A g j=1-2*g:=by
      change nodes A j-g*1=_
      linear_combination hit
    exact donor_guard ok (by simpa only [donorP,k] using q)
  have M:=middle_avoids F o w low nz hd
  rcases frame_sites F (all i) with h|h|h|h|h|h|h|h|h|h
  · exact (start (h ▸ same)).elim
  · exact (head H.donor1 (h ▸ same)).elim
  · exact (head H.donor2 (h ▸ same)).elim
  · exact (M.xr (h ▸ same)).elim
  · exact (M.zr (h ▸ same)).elim
  · exact (M.vr (h ▸ same)).elim
  · exact (M.yr (h ▸ same)).elim
  · exact (rear L (h ▸ same)).elim
  · exact (rear R (h ▸ same)).elim
  · exact h

/-- At an actual output-silent ordinary defect the *original* signed
opening parameter is nonzero. The signed seed is b, not the unit column. -/
theorem blind_signed_scale_live (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) {j : Fin (s+1)} (one : OnlyTo A F.t j) : headBeta g (1-g-nodes A j)≠0 := by
  intro zero
  have sink:=top_sink F.D (cover_full o w low nz hd F.D) F.sink.2.1
  have law:=actual_signed_beta o w low g nz hd sink one
  rw [zero,zero_smul] at law
  have gone (i) (ne : i≠F.t) : signedSecond A b i=0:=by
    have h:=congrFun law i
    change g^2*((1-g-nodes A i)*signedSecond A b i)=0 at h
    have z:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 nz)
    apply (mul_eq_zero.mp z).resolve_left
    exact sub_ne_zero.mpr (fun eq=>ne (blind_sink_clock_unique F o w low nz hd short off eq.symm))
  have pure : signedSecond A b∈silentRows A 5:=by rw [←second_combo];exact (term_membership o).2.1
  have h:=(mem_silent.mp pure) 1 (Φ_mem_treeSpace A .leaf (by decide))
  have l : (∑ i,signedSecond A b i)=signedSecond A b F.t:=by
    apply Finset.sum_eq_single F.t
    · intro i _ ne;exact gone i ne
    · simp
  change (∑ i,signedSecond A b i*1)=0 at h
  simp only [mul_one,l] at h
  obtain ⟨live,clock⟩:=sink_data o w low g nz hd sink
  exact (second_at_sink (b:=b) sink g (hd _) clock).trans_ne (mul_ne_zero (pow_ne_zero 2 nz) live) h

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
