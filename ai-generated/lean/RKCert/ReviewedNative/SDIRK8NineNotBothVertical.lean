module

public import RKCert.ReviewedNative.SDIRK8Vertical11Exit
public import RKCert.ReviewedNative.SDIRK8Vertical12Exit
public import RKCert.ReviewedNative.SDIRK8Vertical21Exit
public import RKCert.ReviewedNative.SDIRK8Vertical22Exit

@[expose] public section

/-! The two genuine first shifts cannot both be special. The last statement uses
only the clocks of the original second and penultimate rows and ordinary tableau
hypotheses. It leaves a singly special shift and the generic pair unresolved. -/
namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {g t u : K}

theorem no_two_special (ng : g≠0)
    (paid : (t=g ∨ t=2*g) → (u=g ∨ u=2*g) → adaptedGates g t u) :
    ¬((t=g ∨ t=2*g) ∧ (u=g ∨ u=2*g)) := by
  rintro ⟨f,r⟩
  have p:=paid f r
  rcases f with h|h <;> rcases r with k|k <;> rw [h,k] at p
  · exact Phase11.impossible g ng p
  · exact Phase12.impossible g ng p
  · exact Phase21.impossible g ng p
  · exact Phase22.impossible g ng p

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem original_no_two_special (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧ ¬((F.t=g ∨ F.t=2*g) ∧ (F.u=g ∨ F.u=2*g)) := by
  obtain ⟨F,h,paid⟩:=physical_double_vertical_gates o w lo ng hd walk
  exact ⟨F,h,no_two_special ng paid⟩

theorem physical_initial_shifts (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j)
    (i j : Fin s) (second : i.val=1) (penultimate : j.val=8) :
    (nodes A i-g≠g ∧ nodes A i-g≠2*g) ∨
    (1-g-nodes A j≠g ∧ 1-g-nodes A j≠2*g) := by
  obtain ⟨F,_,no⟩:=original_no_two_special o w lo ng hd walk
  have early : i=F.spine.node 1:=Fin.ext (second.trans (F.index 1).symm)
  have late : j=F.spine.node 8:=Fin.ext (penultimate.trans (F.index 8).symm)
  rw [early,late]
  change (F.t≠g ∧ F.t≠2*g) ∨ (F.u≠g ∧ F.u≠2*g)
  by_cases f:F.t=g ∨ F.t=2*g
  · exact Or.inr ⟨fun z=>no ⟨f,Or.inl z⟩,fun z=>no ⟨f,Or.inr z⟩⟩
  · exact Or.inl ⟨fun z=>f (Or.inl z),fun z=>f (Or.inr z)⟩

end RKResearch.Certified.Graded.DepthNine.VerticalNodes
