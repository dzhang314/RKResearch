module

public import RKCert.ReviewedNative.GradedPathOneExtraStage

@[expose] public section

/-! At width at most H+1, a true strict H-edge path is the complete
chronological chain. Extra skipped edges and silent interior weights
are allowed. This is a graph theorem over any coefficient type with zero. -/
namespace RKResearch.Certified.GradedPathHeight
variable {R : Type*} [Zero R] {s H : ℕ} {N : Matrix (Fin s) (Fin s) R} {b : Fin s→R}

def chronological (w : s≤H+1) (lt : ∀ i j,N i j≠0 → j<i) : Profile N b H where
  active := fun _=>True
  level := Fin.val
  bound := fun i _=>by have := i.isLt;omega
  output := fun _ _=>trivial
  raises := fun i j _ e=>⟨trivial,lt i j e⟩

theorem chronological_chain (w : s≤H+1) (lt : ∀ i j,N i j≠0 → j<i)
    {first : Fin s} (walk : Steps N b H first) :
    s=H+1 ∧ ∃ P : FullSpine N b H,
      (∀ t,(P.node t).val=t.val) ∧ (∀ i,∃t,P.node t=i) ∧
      (∀ t,(chronological (b:=b) w lt).Alone t.val (P.node t)) := by
  let D:=chronological (N:=N) (b:=b) w lt
  have limit : ∀j,¬Steps N b (H+1) j:=by
    intro j long
    have := (D.steps_bound long).2
    omega
  obtain ⟨P,_⟩:=full_spine limit walk
  have lower:=Fintype.card_le_of_injective P.node P.node.injective
  simp only [Fintype.card_fin] at lower
  have eq : s=H+1:=by omega
  have onto : ∀ i,∃t,P.node t=i:=by
    intro i
    classical
    let S : Finset (Fin s):=Finset.univ.image P.node
    have size : (Finset.univ : Finset (Fin s)).card≤S.card:=by
      dsimp [S]
      rw [Finset.card_image_of_injective _ P.node.injective]
      simp only [Finset.card_univ,Fintype.card_fin,eq,le_refl]
    have full:=Finset.eq_of_subset_of_card_le (Finset.subset_univ S) size
    have mem : i∈S:=by rw [full];exact Finset.mem_univ _
    obtain ⟨t,_,h⟩:=Finset.mem_image.mp mem
    exact ⟨t,h⟩
  have live (i : Fin s) : ∃k,Steps N b k i:=by
    obtain ⟨t,rfl⟩:=onto i
    have h : ∀j : Fin (H+1),∃k,Steps N b k (P.node j):=by
      intro j
      induction j using Fin.reverseInduction with
      | last=>exact ⟨0,P.terminal⟩
      | cast i ih=>
        obtain ⟨n,t⟩:=ih
        exact ⟨n+1,P.node i.succ,P.edge i,t⟩
    exact h t
  have labels:=P.in_every_profile limit D live
  refine ⟨eq,P,labels,onto,?_⟩
  intro t
  refine ⟨trivial,labels t,?_⟩
  intro i _ atLevel
  exact Fin.ext (atLevel.trans (labels t).symm)

end RKResearch.Certified.GradedPathHeight
