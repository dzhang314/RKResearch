module

public import RKCert.ReviewedNative.SDIRK8NinthLocalEntries

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay PackedCuts ShiftedWords GradedPathHeight

/-- The marked heights must avoid the missing site. The rank cut must
also avoid the designated extra mark. All inequalities are in physical
height, not numeric clock order. -/
def eligible (m extra k : ℕ) (e : Entry) :=
  (decide (0<k ∧ k<7 ∧ k≠m ∧ k≠extra) && e.early.all (fun i=>decide (0 < i ∧ i<k ∧ i≠m))) &&
    e.late.all (fun i=>decide (k < i ∧ i<7 ∧ i≠m))

def Inputs {K : Type*} [Field K] (g : K) (clock : ℕ→K) (m extra : ℕ) :=
  ∀ (e : Entry) (k : ℕ),eligible m extra k e=true → scheduled g clock e

def Rejected (K : Type*) [Field K] (m extra : ℕ) := ∀ (g : K) (clock : ℕ→K),
  eval RKCert.Portable.SDIRK8DepthSevenRealDiagonals.d9 g=0 → Inputs g clock m extra → False

theorem actual_inputs {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
    {A : Matrix I I K} {b : I→K} (ord : HasOrder 8 A b) (g : K)
    (D : Profile (edgeMatrix A g) b 7) (clock : ℕ→K) (m extra : ℕ)
    (marks : ∀ r,0<r → r<7 → r≠m → ∀ i,D.active i → D.level i=r → nodes A i=clock r)
    (cuts : ∀ r,0<r → r<7 → r≠m → r≠extra → ∃ i,D.Alone r i) :
    Inputs g clock m extra := by
  intro e k ok
  have v:=Bool.and_eq_true_iff.mp ok
  have t:=Bool.and_eq_true_iff.mp v.1
  have legal : 0<k ∧ k<7 ∧ k≠m ∧ k≠extra := of_decide_eq_true t.1
  have left (i : ℕ) (mem : i∈e.early) : 0 < i ∧ i<k ∧ i≠m :=
    of_decide_eq_true (List.all_eq_true.mp t.2 i mem)
  have right (i : ℕ) (mem : i∈e.late) : k < i ∧ i<7 ∧ i≠m :=
    of_decide_eq_true (List.all_eq_true.mp v.2 i mem)
  obtain ⟨stage,single⟩:=cuts k legal.1 legal.2.1 legal.2.2.1 legal.2.2.2
  apply scheduled_covariance_zero ord g D (by decide) single
  · intro p mem
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp mem
    have h:=left r hr
    exact marks r h.1 (h.2.1.trans legal.2.1) h.2.2
  · intro p mem
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp mem
    have h:=right r hr
    exact marks r (legal.1.trans h.1) h.2.1 h.2.2
  · intro p mem
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp mem
    exact (left r hr).2.1
  · intro p mem
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp mem
    exact (right r hr).1

end RKResearch.Certified.Graded.IntegralWord.LocalRead
