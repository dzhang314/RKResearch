module
public import ERKNativeTwoClockEventThreshold

@[expose] public section
namespace RKCert.Endpoint
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {s : ℕ}

/-- After observing one extra physical row, either the actual
opening hull grows by its actual label or the actual residual
hull does. Their total cannot gain by two. -/
theorem two_clock_event_literal_step_cases
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v w : K→Fin s→K}
    (i : Fin s)
    (single : clockBlockEventSet c U v (i.val+1)=clockBlockEventSet c U v i.val ∨
      clockBlockEventSet c U w (i.val+1)=clockBlockEventSet c U w i.val)
    (more : (clockBlockEventSet c U v i.val).card+(clockBlockEventSet c U w i.val).card <
      (clockBlockEventSet c U v (i.val+1)).card+(clockBlockEventSet c U w (i.val+1)).card) :
    let O := clockBlockEventSet c U v
    let B := clockBlockEventSet c U w
    (c i∉O i.val ∧ O (i.val+1)=insert (c i) (O i.val) ∧ B (i.val+1)=B i.val) ∨
    (c i∉B i.val ∧ B (i.val+1)=insert (c i) (B i.val) ∧ O (i.val+1)=O i.val) := by
  dsimp only
  rcases single with same|same
  · have broke : clockBlockEventSet c U w (i.val+1)≠clockBlockEventSet c U w i.val := by
      intro e
      rw [same,e] at more
      exact Nat.lt_irrefl _ more
    obtain ⟨fresh,shape⟩ := clock_block_event_set_grows_by_exactly_one i broke
    exact Or.inr ⟨fresh,shape,same⟩
  · have broke : clockBlockEventSet c U v (i.val+1)≠clockBlockEventSet c U v i.val := by
      intro e
      rw [same,e] at more
      exact Nat.lt_irrefl _ more
    obtain ⟨fresh,shape⟩ := clock_block_event_set_grows_by_exactly_one i broke
    exact Or.inl ⟨fresh,shape,same⟩

/-- The two exact central measured transitions bracket a genuine
plateau in both hulls, even if unobserved rows lie between them. -/
theorem literal_two_clock_central_transitions
    {c : Fin s→K} {U : Submodule K (Fin s→K)} {v w : K→Fin s→K}
    (cut : Fin s) (r : ℕ)
    (single : ∀ i : Fin s,i < cut →
      clockBlockEventSet c U v (i.val+1)=clockBlockEventSet c U v i.val ∨
      clockBlockEventSet c U w (i.val+1)=clockBlockEventSet c U w i.val)
    (enough : r+4≤(clockBlockEventSet c U v cut.val).card+
      (clockBlockEventSet c U w cut.val).card) :
    let O := clockBlockEventSet c U v
    let B := clockBlockEventSet c U w
    let F (n : ℕ) := (O n).card+(B n).card
    ∃ i o j p : Fin s,i ≤ o ∧ o ≤ j ∧ j ≤ p ∧ p ≤ cut ∧
      o.val=i.val+1 ∧ p.val=j.val+1 ∧ F i.val=r+2 ∧ F o.val=r+3 ∧ F j.val=r+3 ∧ F p.val=r+4 ∧
      O o.val=O j.val ∧ B o.val=B j.val := by
  dsimp only
  let O := clockBlockEventSet c U v
  let B := clockBlockEventSet c U w
  let F (n : ℕ) := (O n).card+(B n).card
  change r+4≤F cut.val at enough
  obtain ⟨i,o,oc,jump,past,current⟩ := literal_two_clock_event_threshold (c:=c) (U:=U) (v:=v) (w:=w)
    cut (show 0<r+3 by omega) single (show r+3≤F cut.val by omega)
  obtain ⟨j,p,pc,leap,before,after⟩ := literal_two_clock_event_threshold (c:=c) (U:=U) (v:=v) (w:=w)
    cut (show 0<r+4 by omega) single enough
  change F i.val+1=r+3 at past
  change F o.val=r+3 at current
  change F j.val+1=r+4 at before
  change F p.val=r+4 at after
  have io : i≤o := by change i.val ≤ o.val; omega
  have jp : j≤p := by change j.val≤p.val; omega
  have oj : o≤j := by
    by_contra wrong
    have ji : j.val ≤ i.val := by
      change ¬o.val ≤ j.val at wrong
      omega
    have vj := Finset.card_le_card (clock_block_event_set_mono c U v ji)
    have wj := Finset.card_le_card (clock_block_event_set_mono c U w ji)
    change (O j.val).card≤(O i.val).card at vj
    change (B j.val).card≤(B i.val).card at wj
    have total : F j.val≤F i.val := Nat.add_le_add vj wj
    omega
  obtain ⟨sameO,sameB⟩ := two_clock_event_sets_constant_on_equal_total (c:=c) (U:=U) (v:=v) (w:=w)
    (show o.val ≤ j.val from oj) (show F o.val=F j.val by omega)
  have inTwo : F i.val=r+2 := by omega
  have inOne : F j.val=r+3 := by omega
  exact ⟨i,o,j,p,io,oj,jp,pc,jump,leap,inTwo,current,inOne,after,sameO,sameB⟩

#print axioms two_clock_event_literal_step_cases
#print axioms literal_two_clock_central_transitions
end
end RKCert.Endpoint
end
