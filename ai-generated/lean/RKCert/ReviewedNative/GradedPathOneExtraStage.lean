module

public import RKCert.ReviewedNative.GradedPathFullWalkSpine
public import RKCert.ReviewedNative.GradedPathHeightPairAt

@[expose] public section
/-! At width depth+2, fixing one full physical walk leaves exactly one
off-walk vertex. Every admissible height assignment agrees on the walk. -/
namespace RKResearch.Certified.GradedPathHeight
variable {I R : Type*} [Zero R] {N : Matrix I I R} {b : I→R} {H : ℕ}

theorem Profile.arrival_lower (D : Profile N b H) {i : I} (active : D.active i) {k : ℕ}
    (w : Arrives N k i) : k≤D.level i := by
  induction k generalizing i with
  | zero=>exact Nat.zero_le _
  | succ k ih=>
    obtain ⟨j,e,tail⟩:=w
    obtain ⟨aj,lt⟩:=D.raises _ _ active e
    have := ih aj tail
    omega

theorem Profile.true_interval (D : Profile N b H) (no : ∀j,¬Steps N b (H+1) j) {i : I}
    (live : ∃ t,Steps N b t i) :
    longestIncoming N H i≤D.level i ∧ D.level i+longestOutgoing N b H i≤H := by
  obtain ⟨v,cap⟩:=D.steps_bound (outgoing_attained no live)
  exact ⟨D.arrival_lower v (incoming_attained H i),cap⟩

namespace FullSpine
variable (P : FullSpine N b H)

theorem in_every_profile (no : ∀j,¬Steps N b (H+1) j) (D : Profile N b H)
    (live : ∀i,∃ t,Steps N b t i) (t : Fin (H+1)) : D.level (P.node t)=t.val := by
  have v:=D.true_interval no (live (P.node t))
  rw [P.front,P.rear] at v
  have := t.isLt
  omega

structure Extra (P : FullSpine N b H) (x : I) : Prop where
  outside : ∀t,P.node t≠x
  covers : ∀i,i=x ∨ ∃t,P.node t=i

theorem unique_extra [Fintype I] (count : Fintype.card I=H+2) : ∃! x,Extra P x := by
  classical
  let im : Finset I:=Finset.univ.image P.node
  have card : imᶜ.card=1:=by
    rw [Finset.card_compl,show im.card=H+1 by
      rw [show im=Finset.univ.image P.node from rfl,
        Finset.card_image_of_injective _ P.node.injective,Finset.card_univ,Fintype.card_fin],count]
    omega
  obtain ⟨x,hx⟩:=Finset.card_eq_one.mp card
  have xn : x∉im:=Finset.mem_compl.mp (by rw [hx];exact Finset.mem_singleton_self _)
  have hit (i : I) (notin : i∉im) : i=x:=by
    have mem:=Finset.mem_compl.mpr notin
    rw [hx] at mem
    exact Finset.mem_singleton.mp mem
  refine ⟨x,⟨fun t eq=>xn (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,eq⟩),?_⟩,?_⟩
  · intro i
    by_cases mem : i∈im
    · obtain ⟨t,_,e⟩:=Finset.mem_image.mp mem
      exact Or.inr ⟨t,e⟩
    · exact Or.inl (hit i mem)
  · intro i other
    apply hit i
    intro mem
    obtain ⟨t,_,e⟩:=Finset.mem_image.mp mem
    exact other.outside t e

theorem Extra.profile_fibres {x : I} (E : Extra P x) (no : ∀j,¬Steps N b (H+1) j)
    (live : ∀i,∃t,Steps N b t i) (D : Profile N b H) :
    ∃ k : Fin (H+1),D.level x=k.val ∧
      D.PairAt k.val x (P.node k) ∧ ∀ t : Fin (H+1),t≠k → D.Alone t.val (P.node t) := by
  have active (i : I) : D.active i:=by obtain ⟨_,w⟩:=live i; exact (D.steps_bound w).1
  let k : Fin (H+1):=⟨D.level x,Nat.lt_succ_of_le (D.bound x (active x))⟩
  have lev:=P.in_every_profile no D live
  refine ⟨k,rfl,⟨(E.outside k).symm,⟨active x,rfl⟩,⟨active _,lev k⟩,?_⟩,?_⟩
  · intro i _ hi
    rcases E.covers i with eq|⟨t,rfl⟩
    · exact Or.inl eq
    · exact Or.inr (congrArg P.node (Fin.ext ((lev t).symm.trans hi)))
  · intro t dif
    refine ⟨active _,lev t,?_⟩
    intro i _ hi
    rcases E.covers i with rfl|⟨u,rfl⟩
    · exact (dif (Fin.ext hi.symm)).elim
    · exact congrArg P.node (Fin.ext ((lev u).symm.trans hi))

end FullSpine
end RKResearch.Certified.GradedPathHeight
