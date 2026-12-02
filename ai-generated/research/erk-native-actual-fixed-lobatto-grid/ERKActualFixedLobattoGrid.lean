module

public import ERKNativePhysicalReflectedScores
public import RKFixedLobattoPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # The original fixed Lobatto scores earned from the literal marker -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse FixedLobattoDoubling Polynomial
open scoped Matrix BigOperators Classical

noncomputable section
variable {K : Type*} [Field K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

private theorem reflect_twice (a : K) : 1-(1-a)=a := by ring

private theorem reflect_injective : Function.Injective (fun a : K=>1-a) := by
  intro a z e
  have re := congrArg (fun x : K=>1-x) e
  simpa only [reflect_twice] using re

theorem physical_reflected_pool (c v : Fin s→K) (a : K) :
    physicalClockPool (fun i=>1-c i) v a=physicalClockPool c v (1-a) := by
  unfold physicalClockPool
  apply Finset.sum_congr rfl
  intro i _
  have e : 1-c i=a ↔ c i=1-a := by
    constructor <;> intro h <;> linear_combination -h
  simp only [e]

private theorem only_live_pool {c v : Fin s→K} {a : K} {t : Fin s}
    (yes : c t=a) (only : ∀ i,c i=a → v i≠0 → i=t) :
    physicalClockPool c v a=v t := by
  unfold physicalClockPool
  rw [Finset.sum_eq_single t]
  · rw [ite_eq_left yes]
  · intro i _ other
    by_cases ci : c i=a
    · rw [ite_eq_left ci]
      by_contra nz
      exact other (only i ci nz)
    · rw [ite_eq_right ci]
  · simp

variable [CharZero K]

structure FixedLobattoGrid (A : Matrix (Fin s) (Fin s) K)
    (b : Fin s→K) (t : Fin s) : Prop where
  originalSeven : (physicalWeightedClocks (nodes A) b).card=7
  reflectedSix : 6≤(physicalWeightedClocks (reflectedClock A) b).card
  allScores : ∀ a∈physicalWeightedClocks (nodes A) b,physicalClockPool (nodes A) b a≠0
  originalLabels : ∀ a,a∈physicalWeightedClocks (nodes A) b ↔
    a=0 ∨ a=1 ∨ interiorQuintic a=0
  fixedReflected : ∀ i,b i≠0 →
    reflectedClock A i=0 ∨ reflectedClock A i=1 ∨ interiorQuintic (reflectedClock A i)=0
  terminalOnly : ∀ i,b i≠0 → nodes A i=1 → i=t

/-- A literal zero-numerator marker whose remainder is physically raw
forces exactly seven original ordinary score labels. The paid six
reflected nonzero scores fill every root of the degree-six off-unit
hull. Neither distinct weighted physical rows nor real positivity is
needed; the strict order hypothesis belongs to the marker producer. -/
theorem actual_fixed_lobatto_grid_of_literal_marker
    (ho : HasOrder 12 A b) {t : Fin s} (live : b t≠0) (unit : nodes A t=1)
    {u : Fin s→K} (raw : u∈(diag b).ker)
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i) :
    FixedLobattoGrid A b t := by
  let c := nodes A
  let y := reflectedClock A
  let L := physicalWeightedClocks c b
  let S := L.erase 1
  let E := (scoredPhysicalClocks y b).erase 0
  let R := E.image (fun a : K=>1-a)
  let P := forwardModelPolynomial K
  have rawRead (i : Fin s) (bi : b i≠0) : u i=0 := by
    have e := congrFun (LinearMap.mem_ker.mp raw) i
    change b i*u i=0 at e
    exact (mul_eq_zero.mp e).resolve_left bi
  have roots (i : Fin s) (bi : b i≠0) (off : i≠t) :
      c i=0 ∨ interiorQuintic (c i)=0 := by
    have e := marker i
    have gone : coordinate (K:=K) t i=0 := by
      classical
      simp [coordinate,Pi.single_apply,off,Ne.symm off]
    rw [rawRead i bi,gone,zero_add] at e
    exact mul_eq_zero.mp e
  have only (i : Fin s) (bi : b i≠0) (atOne : c i=1) : i=t := by
    by_contra off
    rcases roots i bi off with z|z
    · exact one_ne_zero (atOne.symm.trans z)
    · rw [atOne] at z
      norm_num [interiorQuintic] at z
  have rootsS (x : K) (xs : x∈S) : P.eval x=0 := by
    obtain ⟨notOne,xL⟩ := Finset.mem_erase.mp xs
    obtain ⟨i,ce,bi⟩ := mem_physical_weighted_clocks.mp xL
    have off : i≠t := by
      intro e
      subst i
      exact notOne (ce.symm.trans unit)
    rw [←ce,forward_model_eval,mul_eq_zero]
    exact roots i bi off
  have cap : S.card≤6 := by
    by_contra! large
    apply forward_model_ne_zero K
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero S
    · rw [degree_eq_natDegree (forward_model_ne_zero K)]
      exact_mod_cast (forward_model_degree_le K).trans_lt large
    · exact rootsS
  have score (x : K) (xr : x∈R) : x≠1 ∧ physicalClockPool c b x≠0 := by
    obtain ⟨a,ae,rfl⟩ := Finset.mem_image.mp xr
    obtain ⟨an,asc⟩ := Finset.mem_erase.mp ae
    refine ⟨fun e=>an (by linear_combination -e),?_⟩
    have test := mem_scored_physical_clocks.mp asc
    change physicalClockPool (fun i=>1-c i) b a≠0 at test
    rwa [physical_reflected_pool] at test
  have sub : R⊆S := by
    intro x xr
    obtain ⟨nonunit,mass⟩ := score x xr
    refine Finset.mem_erase.mpr ⟨nonunit,?_⟩
    by_contra off
    exact mass (physical_clock_pool_off off)
  have atLeast : 6≤E.card := native_nonzero_reflected_physical_score_floor ho
  have r6 : 6≤R.card := by
    change 6≤(E.image (fun a : K=>1-a)).card
    rwa [Finset.card_image_of_injective E reflect_injective]
  have six : S.card=6 := le_antisymm cap (r6.trans (Finset.card_le_card sub))
  have rEq : R=S := Finset.eq_of_subset_of_card_le sub (by rw [six]; exact r6)
  have rootAll (x : K) (root : P.eval x=0) : x∈S := by
    by_contra absent
    let T := insert x S
    have size : T.card=7 := by
      change (insert x S).card=7
      rw [Finset.card_insert_of_notMem absent,six]
    apply forward_model_ne_zero K
    apply eq_zero_of_degree_lt_of_eval_finset_eq_zero T
    · rw [degree_eq_natDegree (forward_model_ne_zero K),size]
      exact_mod_cast Nat.lt_succ_of_le (forward_model_degree_le K)
    · intro a aa
      rcases Finset.mem_insert.mp aa with rfl|here
      · exact root
      · exact rootsS a here
  have one : (1:K)∈L := mem_physical_weighted_clocks.mpr ⟨t,unit,live⟩
  have seven : L.card=7 := by
    change (L.erase 1).card=6 at six
    have restore := Finset.insert_erase one
    rw [←restore,Finset.card_insert_of_notMem (Finset.notMem_erase _ _),six]
  refine ⟨seven,atLeast.trans (by
      exact (Finset.card_le_card (Finset.erase_subset 0 _)).trans (Finset.card_le_card (Finset.filter_subset _ _))),?_,?_,?_,only⟩
  · intro a aa
    by_cases u : a=1
    · subst a
      rwa [only_live_pool unit (fun i ci bi=>only i bi ci)]
    · exact (score a (rEq.symm ▸ Finset.mem_erase.mpr ⟨u,aa⟩)).2
  · intro a
    constructor
    · intro here
      by_cases u : a=1
      · exact Or.inr (Or.inl u)
      · have p := rootsS a (Finset.mem_erase.mpr ⟨u,here⟩)
        rw [forward_model_eval,mul_eq_zero] at p
        exact p.elim Or.inl (fun r=>Or.inr (Or.inr r))
    · rintro (z|u|r)
      · apply Finset.erase_subset _ _
        exact rootAll a (by rw [forward_model_eval,z,zero_mul])
      · rwa [u]
      · apply Finset.erase_subset _ _
        exact rootAll a (by rw [forward_model_eval,r,mul_zero])
  · intro i bi
    by_cases tEq : i=t
    · subst i
      exact Or.inl (by simp [reflectedClock,unit])
    · rcases roots i bi tEq with zero|root
      · exact Or.inr (Or.inl (by change 1-c i=1; rw [zero,sub_zero]))
      · refine Or.inr (Or.inr ?_)
        change interiorQuintic (1-c i)=0
        rw [interiorQuintic_reflect,root,neg_zero]

#print axioms physical_reflected_pool
#print axioms actual_fixed_lobatto_grid_of_literal_marker

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
