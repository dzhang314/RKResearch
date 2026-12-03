module

public import RKCert.ReviewedNative.SDIRK8NoFifthMonochromatic
public import RKCert.ReviewedNative.SDIRK8DepthSevenFiniteNative
public import RKCert.ReviewedNative.GradedPathHeightDoubletonBudget
public import RKCert.ReviewedNative.GradedPathHeightForwardProfile

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open PackedCuts ShiftedWords GradedPathHeight GradedPathHeight.Profile
variable {K : Type*} [Field K] [CharZero K]

/-- At width at most ten and with no eight-hop path to an original
nonzero output, any actual eight-level profile has exactly ten active
vertices and precisely two split interior levels; the other six height
fibres consist of a single physical stage apiece. -/
theorem two_distinct_in_profile {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I K}
    {b : I→K} (h : HasOrder 8 A b) (width : Fintype.card I≤10) (g : K) (nz : g≠0)
    (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j) (D : Profile (edgeMatrix A g) b 7) :
    Fintype.card I=10 ∧ (∀ i,D.active i) ∧ ∃ m e : Fin 6,m<e ∧
    D.SplitClock (nodes A) (m.val+1) ∧ D.SplitClock (nodes A) (e.val+1) ∧
    ∀ r,r<8 → D.census r=occupants (m.val+1) (e.val+1) r := by
  obtain ⟨_,live⟩:=seven_always h width g
  obtain ⟨m,e,lt,sm,se,_⟩:=D.split_sites_of_no_fifth (nodes A) width (D.all_occupied live)
    (not_five_marked h width g nz short D)
  have distinct : m.val+1≠e.val+1 := by have le : m.val<e.val:=lt; omega
  obtain ⟨wide,active,counts⟩:=D.doubleton_budget (nodes A) width (D.all_occupied live) distinct
    (by omega) (by omega) sm se
  exact ⟨wide,active,m,e,lt,sm,se,counts⟩

/-- Original ordinary order, physical clocks, and strictly increasing
edges. The admitted exception is a genuine chronological eight-hop walk.
In the other case all ten rows lead to a nonzero original output, and
the two split fibres use *longest incoming* strict path height. -/
theorem eight_or_two_distinct {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (h : HasOrder 8 A b) (width : s≤10) (g : K) (nz : g≠0) (tri : A.IsLowerTriangular)
    (diag : ∀ i,A i i=g) : (∃ j,ChronPath A b 8 j) ∨
    (s=10 ∧ (∀ i,∃ n≤7,ChronPath A b n i) ∧
      ∃ (short : ∀ j,¬Steps (edgeMatrix A g) b 8 j) (m e : Fin 6),m<e ∧
        (forwardProfile short).SplitClock (nodes A) (m.val+1) ∧
        (forwardProfile short).SplitClock (nodes A) (e.val+1) ∧
        ∀ r,r<8 → (forwardProfile short).census r=occupants (m.val+1) (e.val+1) r) := by
  by_cases big : ∃ j,ChronPath A b 8 j
  · exact Or.inl big
  have short (j) : ¬Steps (edgeMatrix A g) b 8 j :=
    fun z=>big ⟨j,(steps_iff_chronological g tri diag 8 j).mp z⟩
  obtain ⟨size,act,m,e,lt,sm,se,counts⟩:=two_distinct_in_profile h
    (by simpa only [Fintype.card_fin] using width) g nz short (forwardProfile short)
  refine Or.inr ⟨by simpa only [Fintype.card_fin] using size,?_,short,m,e,lt,sm,se,counts⟩
  intro i
  obtain ⟨n,walk⟩ : ∃ n,Steps (edgeMatrix A g) b n i := act i
  exact ⟨n,walk_bound short walk,(steps_iff_chronological g tri diag n i).mp walk⟩

end RKResearch.Certified.Graded.IntegralWord.LocalRead
