module

public import RKCert.ReviewedNative.SDIRK8BlindSevenPhysical
public import RKCert.ReviewedNative.SDIRK8BlindFile28Closed

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open GradedPathHeight ShiftedWords DonorChart
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- The strict shifted edges are precisely original strictly lower entries.
No positivity of a weight or of an individual coefficient is used. -/
theorem original_forward_edge (lo : A.IsLowerTriangular) {g : K} (hd : ∀ i,A i i=g)
    {i j : Fin s} (h : edgeMatrix A g j i≠0) : i<j ∧ A j i≠0 := by
  have ne : j≠i:=by
    rintro rfl
    simp [edgeMatrix,hd] at h
  have v : A j i≠0:=by simpa only [RearRead.edge_off ne] using h
  refine ⟨?_,v⟩
  by_contra! n
  exact v (lo (show j < i from lt_of_le_of_ne (show j ≤ i from n) ne))

variable [CharZero K]

/-- Every order-eight strict SDIRK method on at most ten stages over
a characteristic-zero field has an eight-edge path ending at a live weight.
No preliminary assumption on its height is made. -/
theorem eight_shifted_steps
    (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular) (g : K)
    (nz : g≠0) (hd : ∀ i,A i i=g) : ∃ i,Steps (edgeMatrix A g) b 8 i := by
  cases s with
  | zero=>
    have enough : 10≤(NonsingularActiveStageFloor.activeSet A b).card:=
      NonsingularActiveStageFloor.active_floor_field o lo (fun i=>(hd i).trans_ne nz) (by decide)
    have upper : (NonsingularActiveStageFloor.activeSet A b).card≤0:=by
      calc
        _ ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 0 := by simp
    omega
  | succ s=>
    apply eight_of_original_files _ o w lo g nz hd
    intro k a z p
    cases k with
    | seven=>exact BlindFile7.closes a z p
    | twentyEight=>exact BlindFile28.closes a z p

/-- Nine strictly increasing original tableau rows, eight separately
nonzero taps, and an individually nonzero final output coefficient. -/
theorem eight_original_edges
    (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular) (g : K)
    (nz : g≠0) (hd : ∀ i,A i i=g) :
    ∃ i0 i1 i2 i3 i4 i5 i6 i7 i8 : Fin s,
      i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < i5 ∧ i5 < i6 ∧ i6 < i7 ∧ i7 < i8 ∧
      A i1 i0≠0 ∧ A i2 i1≠0 ∧ A i3 i2≠0 ∧ A i4 i3≠0 ∧
      A i5 i4≠0 ∧ A i6 i5≠0 ∧ A i7 i6≠0 ∧ A i8 i7≠0 ∧ b i8≠0 := by
  obtain ⟨i0,h⟩:=eight_shifted_steps o w lo g nz hd
  obtain ⟨i1,e1,h⟩:=h
  obtain ⟨l1,a1⟩:=original_forward_edge lo hd e1
  obtain ⟨i2,e2,h⟩:=h
  obtain ⟨l2,a2⟩:=original_forward_edge lo hd e2
  obtain ⟨i3,e3,h⟩:=h
  obtain ⟨l3,a3⟩:=original_forward_edge lo hd e3
  obtain ⟨i4,e4,h⟩:=h
  obtain ⟨l4,a4⟩:=original_forward_edge lo hd e4
  obtain ⟨i5,e5,h⟩:=h
  obtain ⟨l5,a5⟩:=original_forward_edge lo hd e5
  obtain ⟨i6,e6,h⟩:=h
  obtain ⟨l6,a6⟩:=original_forward_edge lo hd e6
  obtain ⟨i7,e7,h⟩:=h
  obtain ⟨l7,a7⟩:=original_forward_edge lo hd e7
  obtain ⟨i8,e8,h⟩:=h
  obtain ⟨l8,a8⟩:=original_forward_edge lo hd e8
  exact ⟨i0,i1,i2,i3,i4,i5,i6,i7,i8,l1,l2,l3,l4,l5,l6,l7,l8,a1,a2,a3,a4,a5,a6,a7,a8,h⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
