module

public import RKCert.ReviewedNative.GradedPathOneExtraStage

@[expose] public section
/-! The entire interval of positions of the extra stage, including both
ends, is realizable. No assertion of a full walk through that stage is
needed. This concerns graph covers, not changes to A or b. -/
namespace RKResearch.Certified.GradedPathHeight.FullSpine
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b : I→R} {H : ℕ}
variable {P : FullSpine N b H} {x : I}

theorem Extra.exact_levels (E : Extra P x) (no : ∀j,¬Steps N b (H+1) j)
    (live : ∀i,∃t,Steps N b t i) (d : I→ℕ) :
    (∃ D : Profile N b H,D.level=d) ↔
      (∀t,d (P.node t)=t.val) ∧ longestIncoming N H x≤d x ∧ d x+longestOutgoing N b H x≤H := by
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨P.in_every_profile no D live,D.true_interval no (live x)⟩
  · rintro ⟨grid,lo,hi⟩
    let F:=forwardProfile no
    let B:=of_no_longer no
    have active (D : Profile N b H) (i : I) : D.active i:=by
      obtain ⟨_,w⟩:=live i
      exact (D.steps_bound w).1
    have same (i : I) (diff : i≠x) : d i=F.level i ∧ d i=B.level i:=by
      obtain ⟨t,rfl⟩:=(E.covers i).resolve_left diff
      exact ⟨(grid t).trans (P.in_every_profile no F live t).symm,
        (grid t).trans (P.in_every_profile no B live t).symm⟩
    have cap (i : I) : F.level i≤d i ∧ d i≤B.level i:=by
      by_cases e : i=x
      · subst i
        change longestIncoming N H x≤d x ∧ d x≤H-longestOutgoing N b H x
        omega
      · exact ⟨(same i e).1.ge,(same i e).2.le⟩
    refine ⟨⟨fun _=>True,d,fun i _=>(cap i).2.trans (B.bound i (active B i)),fun _ _=>trivial,?_⟩,rfl⟩
    intro i j _ e
    have f:=(F.raises i j (active F i) e).2
    have r:=(B.raises i j (active B i) e).2
    refine ⟨trivial,?_⟩
    by_cases eq : i=x
    · subst i
      have diff : j≠x:=fun eq=>by rw [eq] at f;exact (lt_irrefl _ f)
      rw [(same j diff).1]
      exact f.trans_le (cap x).1
    · rw [(same i eq).2]
      exact (cap j).2.trans_lt r

theorem Extra.possible_extra_levels (E : Extra P x) (no : ∀j,¬Steps N b (H+1) j)
    (live : ∀i,∃t,Steps N b t i) (m : ℕ) :
    (∃ D : Profile N b H,D.level x=m) ↔
      longestIncoming N H x≤m ∧ m+longestOutgoing N b H x≤H := by
  constructor
  · rintro ⟨D,h⟩
    simpa only [←h] using D.true_interval no (live x)
  · intro both
    classical
    let d (i : I):=if i=x then m else longestIncoming N H i
    have eq : d x=m:=ite_eq_left rfl
    have grid (t : Fin (H+1)) : d (P.node t)=t.val:=by simp only [d,ite_eq_right (E.outside t),P.front]
    obtain ⟨D,h⟩:=(E.exact_levels no live d).2 ⟨grid,by simpa only [eq] using both⟩
    exact ⟨D,(congrFun h x).trans eq⟩

theorem Extra.all_tight_iff (E : Extra P x) (no : ∀j,¬Steps N b (H+1) j) (live : ∀i,∃t,Steps N b t i) :
    (∀ i,∃ k t,k+t=H ∧ Arrives N k i ∧ Steps N b t i) ↔
      longestIncoming N H x+longestOutgoing N b H x=H := by
  constructor
  · exact fun h=>(on_full_walk_iff no (live x)).1 (h x)
  · intro h i
    apply (on_full_walk_iff no (live i)).2
    rcases E.covers i with rfl|⟨t,rfl⟩
    · exact h
    · rw [P.front,P.rear]
      have := t.isLt
      omega

end RKResearch.Certified.GradedPathHeight.FullSpine
