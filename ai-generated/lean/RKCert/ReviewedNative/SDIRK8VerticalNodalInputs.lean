module

public import RKCert.ReviewedNative.SDIRK8NineVerticalClocks
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The replacement cubic at a vertical end is formed from the three
initial clocks of the actual ten-row tableau. For the opposite end we
use the three original-coordinate factors, hence minus the local cubic. -/
namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes
open GradedPathHeight GradedPathHeight.Words ShiftedWords ShiftedProbes RearRead
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}

def frontList (g t : K) : List (Letter K) := [.mark g,.mark (g+t),.mark (g+2*t)]
def rearList (g u : K) : List (Letter K) := [.mark (1-g),.mark (1-g-u),.mark (1-g-2*u)]
def triple (a b c z : K) := (z-a)*(z-b)*(z-c)

theorem front_value (A : Matrix (Fin s) (Fin s) K) (g t : K) (i : Fin s) :
    run A (frontList g t) 1 i=triple g (g+t) (g+2*t) (nodes A i) := by
  change act A (.mark (g+2*t)) (act A (.mark (g+t)) (act A (.mark g) 1)) i=_
  simp only [act_mark,Words.diag,Pi.one_apply,triple]
  ring

theorem rear_value (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g u : K) (i : Fin s) :
    wordRow A b (rearList g u) i=b i*triple (1-g) (1-g-u) (1-g-2*u) (nodes A i) := by
  simp only [rearList,wordRow,adjAct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Graded.diag_apply,triple]
  ring

theorem triple_zero {a b c z : K} (h : z=a ∨ z=b ∨ z=c) : triple a b c z=0 := by
  rcases h with e|e|e <;> simp [triple,e]

private theorem first_four {j : Fin 10} (h : j.val<4) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by
  fin_cases j <;> simp_all

private theorem last_four {j : Fin 10} (h : 5<j.val) : j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by
  fin_cases j <;> simp_all

variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem front_cut (F : Frame A b g) {a d c : K}
    (early : ∀j : Fin 10,j.val<4 → nodes A (F.spine.node j)=a ∨ nodes A (F.spine.node j)=d ∨
      nodes A (F.spine.node j)=c) :
    F.cover.Col 4 (fun i=>triple a d c (nodes A i)) := by
  intro i _ nz
  obtain ⟨j,rfl⟩:=F.all i
  rw [(F.alone j).2.1]
  by_contra! bad
  exact nz (triple_zero (early j bad))

theorem rear_cut (F : Frame A b g) {a d c : K}
    (late : ∀j : Fin 10,5<j.val → nodes A (F.spine.node j)=a ∨ nodes A (F.spine.node j)=d ∨
      nodes A (F.spine.node j)=c) :
    F.cover.Row 5 (fun i=>b i*triple a d c (nodes A i)) := by
  intro i nz
  obtain ⟨j,rfl⟩:=F.all i
  refine ⟨(F.alone j).1,?_⟩
  rw [(F.alone j).2.1]
  by_contra! bad
  exact nz (mul_eq_zero_of_right _ (triple_zero (late j bad)))

theorem phase_cuts (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends)
    (third : nodes A (F.spine.node 3)=g ∨ nodes A (F.spine.node 3)=g+F.t)
    (third' : nodes A (F.spine.node 6)=1-g ∨ nodes A (F.spine.node 6)=1-g-F.u) :
    F.cover.Col 4 (run A (frontList g F.t) 1) ∧ F.cover.Row 5 (wordRow A b (rearList g F.u)) := by
  obtain ⟨z,f1,f2,r2,r1,zk⟩:=F.original_six_end_clocks o lo ng hd h
  constructor
  · have vec : run A (frontList g F.t) 1=fun i=>triple g (g+F.t) (g+2*F.t) (nodes A i):=funext (front_value A g F.t)
    rw [vec]
    apply front_cut
    intro j jh
    rcases first_four jh with rfl|rfl|rfl|rfl
    · exact Or.inl z
    · exact Or.inr (Or.inl f1)
    · exact Or.inr (Or.inr f2)
    · exact third.elim Or.inl (fun eq=>Or.inr (Or.inl eq))
  · have vec : wordRow A b (rearList g F.u)=
        fun i=>b i*triple (1-g) (1-g-F.u) (1-g-2*F.u) (nodes A i):=funext (rear_value A b g F.u)
    rw [vec]
    apply rear_cut
    intro j jh
    rcases last_four jh with rfl|rfl|rfl|rfl
    · exact third'.elim Or.inl (fun eq=>Or.inr (Or.inl eq))
    · exact Or.inr (Or.inr r2)
    · exact Or.inr (Or.inl r1)
    · exact Or.inl zk

end RKResearch.Certified.Graded.DepthNine.VerticalNodes
