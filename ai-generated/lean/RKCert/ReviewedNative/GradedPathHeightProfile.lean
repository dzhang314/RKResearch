module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Find

@[expose] public section

/-! A height cover of all predecessors of individually nonzero outputs,
with no assumption that matrix entries skip at most one level. Longest
path length and nonzero matrix powers are different notions. -/
namespace RKResearch.Certified.GradedPathHeight

variable {I R : Type*}

def Steps [Zero R] (N : Matrix I I R) (b : I → R) : ℕ → I → Prop
  | 0,j => b j≠0
  | n+1,j => ∃ i,N i j≠0 ∧ Steps N b n i

structure Profile [Zero R] (N : Matrix I I R) (b : I → R) (H : ℕ) where
  active : I → Prop
  level : I → ℕ
  bound : ∀ i, active i → level i≤H
  output : ∀ i, b i≠0 → active i
  raises : ∀ i j, active i → N i j≠0 → active j ∧ level j<level i

section Graph
variable [Zero R] {N : Matrix I I R} {b : I → R} {H : ℕ}

noncomputable def of_no_longer (no : ∀ j, ¬ Steps N b (H+1) j) : Profile N b H := by
  classical
  let reached (j : I) (k : ℕ) := Steps N b k j
  let height (j : I) := Nat.findGreatest (reached j) H
  let live (j : I) := ∃ k≤H, reached j k
  have le (j) : height j≤H := Nat.findGreatest_le _
  have reach {j} (hj : live j) : reached j (height j) := by
    obtain ⟨k,hk,w⟩ := hj
    exact Nat.findGreatest_spec hk w
  refine ⟨live,fun i=>H-height i,?_,?_,?_⟩
  · exact fun i _=>Nat.sub_le _ _
  · exact fun i w=>⟨0,Nat.zero_le _,w⟩
  · intro i j hi e
    have step : reached j (height i+1) := ⟨i,e,reach hi⟩
    have hle := le i
    have jle := le j
    have small : height i<H := by
      by_contra! bad
      have fixed : height i=H := by omega
      rw [fixed] at step
      exact no j step
    have large : height i+1≤height j := Nat.le_findGreatest (by omega) step
    exact ⟨⟨height i+1,by omega,step⟩,by omega⟩

namespace Profile
variable (D : Profile N b H)

theorem steps_bound : ∀ {n : ℕ} {j : I},Steps N b n j → D.active j ∧ D.level j+n≤H := by
  intro n
  induction n with
  | zero =>
    intro j z
    have h := D.output j z
    exact ⟨h,by simpa only [Nat.add_zero] using D.bound j h⟩
  | succ n ih =>
    intro j s
    obtain ⟨i,e,tail⟩ := s
    obtain ⟨hi,lim⟩ := ih tail
    obtain ⟨hj,inc⟩ := D.raises i j hi e
    exact ⟨hj,by omega⟩

/-- Equality forces each unit of height to be visited by the actual path;
choosing one witness product from a matrix power is never necessary. -/
theorem occupied_interval : ∀ {n : ℕ} {j : I},Steps N b n j → D.level j+n=H →
    ∀ t,D.level j≤t → t≤H → ∃ i,D.active i ∧ D.level i=t := by
  intro n
  induction n with
  | zero =>
    intro j w tight t lo up
    exact ⟨j,D.output j w,by omega⟩
  | succ n ih =>
    intro j w tight t lo up
    obtain ⟨i,e,tail⟩ := w
    obtain ⟨hi,lim⟩ := D.steps_bound tail
    obtain ⟨hj,inc⟩ := D.raises i j hi e
    by_cases eq : D.level j=t
    · exact ⟨j,hj,eq⟩
    · exact ih tail (by omega) t (by omega) up

theorem all_occupied {j : I} (w : Steps N b H j) (t : ℕ) (lim : t≤H) :
    ∃ i,D.active i ∧ D.level i=t := by
  have gap := (D.steps_bound w).2
  exact D.occupied_interval w (by omega) t (by omega) lim

end Profile
end Graph
end RKResearch.Certified.GradedPathHeight
