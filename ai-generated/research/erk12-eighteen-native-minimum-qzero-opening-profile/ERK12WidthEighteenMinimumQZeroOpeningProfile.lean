module
public import ERK12WidthEighteenMinimumQZeroTwoCompletions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair LobattoIntervals
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The actual first physical reads determine the nominal head values.
Interpolation is only over the genuine five fixed labels; no raw
value at the foreign numeric zero is imputed by this construction. -/
structure MinimumQZeroOpeningProfile (R : Finset (Fin 18)) (c w : Fin 18→ℝ)
    (i : Fin 18) (S : Finset ℝ) (P : ℝ[X]) : Prop where
  five : S.card=5
  model : ∀ a : ℝ,a∈S ↔ originalLobattoClockD a=0
  degree : P.natDegree ≤ 4
  nonzero : P≠0
  evaluated : ∀ a∈S,P.eval a≠0
  paid : ∀ a∈S,∃ j∈R,j < i ∧ c j=a ∧ w j=P.eval a
  fresh : ∀ j∈R,j∉completionRows R c → c j∈S → w j=P.eval (c j)

/-- With the first completion known, the exact five-point opening
profile and all its original evaluations are earned from HasOrder
and the actual suffix relation. -/
theorem actual_real_minimum_qzero_opening_profile
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i : Fin 18} (iC : i∈completionRows (minimumEightPrefixRows M) (nodes A)) :
    ∃ S P,MinimumQZeroOpeningProfile (minimumEightPrefixRows M) (nodes A) w i S P := by
  let R := minimumEightPrefixRows M
  let c := nodes A
  have outside (j : Fin 18) (jR : j∈R) : ¬live U j :=
    ((minimum_eight_prefix_rows_actual M).2 j jR).2.2
  obtain ⟨z,ordered,_,grid⟩ := real_lobatto_five_exact_boxes
  let S : Finset ℝ := Finset.univ.image z
  have five : S.card=5 := by
    change (Finset.univ.image z).card=5
    rw [Finset.card_image_of_injective _ ordered.injective,Finset.card_univ,Fintype.card_fin]
  have model (x : ℝ) : x∈S ↔ originalLobattoClockD x=0 := by
    change x∈Finset.univ.image z ↔ _
    rw [grid]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
  obtain ⟨iR,v,vR,vi,same⟩ := mem_completion_rows.mp iC
  have seen := actual_minimum_qzero_completion_after_all_openings strict ho f6 last D F prot Head
    w4 quiet M marker gU rel vi vR iR same
  have opening (x : ℝ) (hx : x∈S) :
      ∃ j∈R,c j=x ∧ b j=0 ∧ w j≠0 ∧ ∀ k : Fin 18,k < j → ¬live U k → c k≠x := by
    have root := (model x).mp hx
    obtain ⟨k,kR,_,kc⟩ := seen x root
    exact actual_minimum_qzero_earliest_opening_raw strict last prot F Head w4 M marker gU rel
      root ⟨k,kR,kc⟩
  choose ρ ρR ρc _ ρw none using opening
  have earliest (x : ℝ) (hx : x∈S) (j : Fin 18) (jR : j∈R) (eq : c j=x) :
      ρ x hx ≤ j :=
    le_of_not_gt (fun lt=>none x hx j lt (outside j jR) eq)
  let y : ℝ→ℝ := fun x=>if hx : x∈S then w (ρ x hx) else 0
  let P := Lagrange.interpolate S id y
  have value (x : ℝ) (hx : x∈S) : P.eval x=w (ρ x hx) := by
    have read := Lagrange.eval_interpolate_at_node y (Set.injOn_id _) hx
    simpa only [P,y,id_eq,dif_pos hx] using read
  have values (x : ℝ) (hx : x∈S) : P.eval x≠0 := by rw [value x hx]; exact ρw x hx
  have nz : P≠0 := by
    intro eq
    have a : z 0∈S := Finset.mem_image_of_mem z (Finset.mem_univ 0)
    exact values (z 0) a (by rw [eq,eval_zero])
  have rawDegree := Lagrange.degree_interpolate_lt y (Set.injOn_id (↑S : Set ℝ))
  have bound : P.natDegree≤4 := by
    change P.degree < (S.card:WithBot ℕ) at rawDegree
    rw [five] at rawDegree
    have cap := (natDegree_lt_iff_degree_lt nz).mpr rawDegree
    omega
  refine ⟨S,P,⟨five,model,bound,nz,values,?_,?_⟩⟩
  · intro x hx
    obtain ⟨k,kR,ki,kc⟩ := seen x ((model x).mp hx)
    exact ⟨ρ x hx,ρR x hx,(earliest x hx k kR kc).trans_lt ki,ρc x hx,(value x hx).symm⟩
  · intro j jR fresh hj
    rw [value (c j) hj]
    have le : ρ (c j) hj ≤ j := earliest _ hj j jR rfl
    apply congrArg w
    apply le_antisymm _ le
    apply le_of_not_gt
    intro lt
    exact fresh (mem_completion_rows.mpr ⟨jR,ρ (c j) hj,ρR _ hj,lt,ρc _ hj⟩)

#print axioms actual_real_minimum_qzero_opening_profile

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
