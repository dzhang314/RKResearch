module

public import RKCert.ReviewedNative.SDIRK8NineJointDelay
public import RKCert.ReviewedNative.SDIRK8NineDelayedPhysicalPencils

@[expose] public section

/-! Joint loss at the actual third singleton is impossible. If just
one end is delayed the twice-hopped physical sandwich is nonzero.
This neither rules out a full nine-edge chain nor asserts both ends
are visible at their unshifted third-height slots. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight GradedPathHeight.Words ShiftedWords ShiftedProbes
open DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem either_head (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (h : F.Ends) :
    F.frontHead (F.spine.node 3)≠0 ∨ F.rearHead (F.spine.node 6)≠0 := by
  by_cases f : F.frontHead (F.spine.node 3)=0
  · right
    intro r
    exact F.no_joint_delay o ng F.t F.u ⟨F.cover.col_without_site (F.alone 3) h.front f,
      F.cover.row_without_site (k:=5) (F.alone 6) h.rear r⟩
  · exact Or.inl f

private theorem two_live (F : Frame A b g) (o : HasOrder 8 A b) (t u : K)
    {k : ℕ} {i j l : Fin 10} (s₀ : F.cover.Alone k (F.spine.node i))
    (s₁ : F.cover.Alone (k+1) (F.spine.node j)) (s₂ : F.cover.Alone (k+2) (F.spine.node l))
    (tap₁ : edgeMatrix A g (F.spine.node j) (F.spine.node i)≠0)
    (tap₂ : edgeMatrix A g (F.spine.node l) (F.spine.node j)≠0)
    (f : F.cover.Col k (high A g t)) (r : F.cover.Row (k+2) (low A b g u))
    (f₀ : high A g t (F.spine.node i)≠0) (r₂ : low A b g u (F.spine.node l)≠0) :
    trace g t u [.hop g,.hop g]≠0 := by
  let N:=edgeMatrix A g
  have adv : F.cover.Col (k+1) (fw N 1 (high A g t)):=F.cover.col_power f 1
  have adv₂ : F.cover.Col (k+2) (fw N 1 (fw N 1 (high A g t))):=F.cover.col_power adv 1
  have z₁:=F.cover.col_step s₀ s₁ f f₀ tap₁
  have z₂:=F.cover.col_step s₁ s₂ adv z₁ tap₂
  rw [←trace_true o _ _ _ _ (by change 2≤3;decide)]
  change low A b g u ⬝ᵥ act A (.hop g) (act A (.hop g) (high A g t))≠0
  simp only [act_hop]
  rw [F.cover.singleton_dot s₂ r adv₂]
  exact mul_ne_zero r₂ z₂

theorem delayed_two_live (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0) (h : F.Ends)
    (lost : F.frontHead (F.spine.node 3)=0 ∨ F.rearHead (F.spine.node 6)=0) :
    trace g F.t F.u [.hop g,.hop g]≠0 := by
  have either:=F.either_head o ng h
  have live:=F.delayed_ends_live o ng F.t F.u
  rcases lost with f|r
  · have low:=F.cover.col_without_site (F.alone 3) h.front f
    exact F.two_live o F.t F.u (k:=4) (F.alone 4) (F.alone 5) (F.alone 6)
      (F.spine.edge 4) (F.spine.edge 5) low h.rear (live.1 low) (either.resolve_left (not_not_intro f))
  · have up:=F.cover.row_without_site (k:=5) (F.alone 6) h.rear r
    exact F.two_live o F.t F.u (k:=3) (F.alone 3) (F.alone 4) (F.alone 5)
      (F.spine.edge 3) (F.spine.edge 4) h.front up (either.resolve_right (not_not_intro r)) (live.2 up)

/-- An actual nine-edge path, not a hypothesized shape of a relaxed
scalar system. Uniform five-slot tests and the two actual conclusions
use one and the same literal spine. -/
theorem original_no_joint_delay (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃ F : Frame A b g,F.Ends ∧
      (∀t,¬F.cover.Col 5 (high A g t) ∧ ¬F.cover.Row 4 (low A b g t)) ∧
      (∀t u,¬(F.cover.Col 4 (high A g t) ∧ F.cover.Row 5 (low A b g u))) ∧
      (F.frontHead (F.spine.node 3)≠0 ∨ F.rearHead (F.spine.node 6)≠0) ∧
      (trace g F.t F.u (three g)=0 → trace g F.t F.u [.hop g,.hop g]≠0) := by
  obtain ⟨F⟩:=physical_frame w lo g hd walk
  have h:=F.ends o lo ng hd
  exact ⟨F,h,fun t=>⟨F.fronts_on_five o ng t,F.rears_on_five o ng t⟩,
    F.no_joint_delay o ng,F.either_head o ng h,
    fun z=>F.delayed_two_live o ng h ((F.coupling_zero_iff o h).mp z).symm⟩

end RKResearch.Certified.Graded.DepthNine.Frame
