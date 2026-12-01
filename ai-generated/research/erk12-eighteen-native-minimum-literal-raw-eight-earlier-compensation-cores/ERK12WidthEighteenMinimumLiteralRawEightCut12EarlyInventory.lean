module
public import ERK12WidthEighteenMinimumLiteralRawEightCut12Fresh
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- Exact original allowed-prefix inventory at cut 12. There is
one extra original allowed row besides physical origin and the
three measured living rows. It is genuinely living, strictly
before the third, and repeats zero or one of the two first
nonzero clock labels. The result allows the physical origin's
weight to be zero and does not choose the older reused class. -/
theorem actual_minimum_literal_raw_eight_cut12_one_early_extra
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    {ix : Fin 3→Fin 18} (E : EarlyThreeLivingDonorRows A b ix) (cut : (ix 2).val=12) :
    ∃ k : Fin 18,k < ix 2 ∧ k≠0 ∧ k≠ix 0 ∧ k≠ix 1 ∧ b k≠0 ∧
      (nodes A k=0 ∨ nodes A k=nodes A (ix 0) ∨ nodes A k=nodes A (ix 1)) ∧
      ∀ i : Fin 18,i ≤ ix 2 →
        (i=0 ∨ b i≠0 ↔ i∈insert k ({0,ix 0,ix 1,ix 2}:Finset (Fin 18))) := by
  classical
  let R := (physicalZeroSites b).erase 0
  let T := Finset.Iic (ix 2)
  let U := T.filter (fun i=>i=0 ∨ b i≠0)
  let D : Finset (Fin 18) := {0,ix 0,ix 1,ix 2}
  have c0 : nodes A (0:Fin 18)=0 := by
    simp [nodes,Matrix.mulVec,dotProduct,fun j=>strict 0 j (Fin.zero_le j)]
  have nonOrigin (q : Fin 3) : (0:Fin 18)≠ix q := by
    intro e
    exact E.nonzero q ((congrArg (nodes A) e).symm.trans c0)
  have separated (q j : Fin 3) (ne : q≠j) : ix q≠ix j :=
    fun e=>ne (E.separate (congrArg (nodes A) e))
  have rawMem (i : Fin 18) : i∈R ↔ i≠0 ∧ b i=0 := by
    simp only [R,Finset.mem_erase,mem_physicalZeroSites]
  have allowMem (i : Fin 18) : i∈U ↔ i ≤ ix 2 ∧ (i=0 ∨ b i≠0) := by
    simp only [U,T,Finset.mem_filter,Finset.mem_Iic]
  have dis : Disjoint R U := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    obtain ⟨origin,zero⟩ := (rawMem i).mp hi
    exact ((allowMem i).mp hu).2.elim origin (fun nz=>nz zero)
  have union : R∪U=T := by
    ext i
    constructor
    · intro present
      apply Finset.mem_Iic.mpr
      rcases Finset.mem_union.mp present with r|u
      · exact (actual_entirely_raw_eight_all_zeros_before_third strict ho raw E eight i
          ((rawMem i).mp r).2).le
      · exact ((allowMem i).mp u).1
    · intro present
      by_cases allowed : i=0 ∨ b i≠0
      · exact Finset.mem_union.mpr (Or.inr ((allowMem i).mpr ⟨Finset.mem_Iic.mp present,allowed⟩))
      · have o : i≠0 := fun e=>allowed (Or.inl e)
        have bz : b i=0 := by by_contra nz; exact allowed (Or.inr nz)
        exact Finset.mem_union.mpr (Or.inl ((rawMem i).mpr ⟨o,bz⟩))
  have nT : T.card=13 := by
    change (Finset.Iic (ix 2)).card=13
    rw [Fin.card_Iic,cut]
  have nU : U.card=5 := by
    have e := Finset.card_union_of_disjoint dis
    rw [union,nT,show R.card=8 from eight] at e
    omega
  have nD : D.card=4 := by
    have z : (0:Fin 18)∉({ix 0,ix 1,ix 2}:Finset (Fin 18)) := by simp [nonOrigin]
    have first : ix 0∉({ix 1,ix 2}:Finset (Fin 18)) := by
      simp [separated 0 1 (by decide),separated 0 2 (by decide)]
    have second : ix 1∉({ix 2}:Finset (Fin 18)) := by simp [separated 1 2 (by decide)]
    change ({0,ix 0,ix 1,ix 2}:Finset (Fin 18)).card=4
    rw [Finset.card_insert_of_notMem z,Finset.card_insert_of_notMem first,
      Finset.card_insert_of_notMem second,Finset.card_singleton]
  have sub : D⊆U := by
    intro i hi
    change i∈({0,ix 0,ix 1,ix 2}:Finset (Fin 18)) at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact (allowMem _).mpr ⟨Fin.zero_le _,Or.inl rfl⟩
    · exact (allowMem _).mpr ⟨E.beforeThird 0,Or.inr (E.live 0)⟩
    · exact (allowMem _).mpr ⟨E.beforeThird 1,Or.inr (E.live 1)⟩
    · exact (allowMem _).mpr ⟨le_rfl,Or.inr (E.live 2)⟩
  have nExtra : (U\D).card=1 := by rw [Finset.card_sdiff_of_subset sub,nU,nD]
  obtain ⟨k,only⟩ := Finset.card_eq_one.mp nExtra
  have selected : k∈U\D := by rw [only]; exact Finset.mem_singleton_self _
  obtain ⟨ku,notD⟩ := Finset.mem_sdiff.mp selected
  have nots (i : Fin 18) (h : i∈D) : k≠i := fun e=>notD (e.symm ▸ h)
  have o : k≠0 := nots 0 (by simp [D])
  have f : k≠ix 0 := nots _ (by simp [D])
  have g : k≠ix 1 := nots _ (by simp [D])
  have d : k≠ix 2 := nots _ (by simp [D])
  have kl : k < ix 2 := lt_of_le_of_ne ((allowMem k).mp ku).1 d
  have kb : b k≠0 := ((allowMem k).mp ku).2.resolve_left o
  refine ⟨k,kl,o,f,g,kb,E.paidPrefix k kl kb,?_⟩
  intro i hi
  change (i=0 ∨ b i≠0 ↔ i∈insert k D)
  constructor
  · intro allowed
    have inside : i∈U := (allowMem i).mpr ⟨hi,allowed⟩
    by_cases known : i∈D
    · exact Finset.mem_insert_of_mem known
    · have extra : i∈U\D := Finset.mem_sdiff.mpr ⟨inside,known⟩
      rw [only] at extra
      exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp extra))
  · intro inSet
    have iu : i∈U := by
      rcases Finset.mem_insert.mp inSet with eq|inD
      · subst i
        exact ku
      · exact sub inD
    exact ((allowMem i).mp iu).2

#print axioms actual_minimum_literal_raw_eight_cut12_one_early_extra

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
