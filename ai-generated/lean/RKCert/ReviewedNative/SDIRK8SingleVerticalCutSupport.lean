module

public import RKCert.ReviewedNative.SDIRK8HybridProbeReads
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Separate the two cubic cut obligations: either one can be used while the
opposite fourth clock is still completely undetermined. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid
open GradedPathHeight ShiftedWords ShiftedProbes RearRead VerticalNodes
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K}

private theorem first_four {j : Fin 10} (h : j.val<4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
  fin_cases j <;> simp_all

private theorem last_four {j : Fin 10} (h : 5<j.val) : j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by
  fin_cases j <;> simp_all

theorem front_cubic_cut (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends)
    (third : nodes A (F.spine.node 3)=g ∨ nodes A (F.spine.node 3)=g+F.t) :
    F.cover.Col 4 (run A (frontList g F.t) 1) := by
  obtain ⟨z,f1,f2,_,_,_⟩:=F.original_six_end_clocks o lo ng hd h
  have vec : run A (frontList g F.t) 1=fun i=>triple g (g+F.t) (g+2*F.t) (nodes A i):=funext (front_value A g F.t)
  rw [vec]
  apply front_cut
  intro j jh
  rcases first_four jh with rfl|rfl|rfl|rfl
  · exact Or.inl z
  · exact Or.inr (Or.inl f1)
  · exact Or.inr (Or.inr f2)
  · exact third.elim Or.inl (fun eq=>Or.inr (Or.inl eq))

theorem rear_cubic_cut (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends)
    (third : nodes A (F.spine.node 6)=1-g ∨ nodes A (F.spine.node 6)=1-g-F.u) :
    F.cover.Row 5 (wordRow A b (rearList g F.u)) := by
  obtain ⟨_,_,_,r2,r1,zk⟩:=F.original_six_end_clocks o lo ng hd h
  have vec : wordRow A b (rearList g F.u)=
      fun i=>b i*triple (1-g) (1-g-F.u) (1-g-2*F.u) (nodes A i):=by
    exact funext (rear_value A b g F.u)
  rw [vec]
  apply rear_cut
  intro j jh
  rcases last_four jh with rfl|rfl|rfl|rfl
  · exact third.elim Or.inl (fun eq=>Or.inr (Or.inl eq))
  · exact Or.inr (Or.inr r2)
  · exact Or.inr (Or.inl r1)
  · exact Or.inl zk

end RKResearch.Certified.Graded.DepthNine.Hybrid
