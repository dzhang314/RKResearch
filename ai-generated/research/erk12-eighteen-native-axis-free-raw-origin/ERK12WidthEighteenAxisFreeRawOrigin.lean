module
public import ERK12WidthEighteenRawOriginSelection
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A positive raw origin rank debit forces the original output weight
at physical index zero to vanish. -/
theorem actual_raw_six_origin_debit_forces_zero_origin_weight
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (debit : WidthGhostRank A b 6 <
      finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))) :
    b 0=0 := by
  obtain ⟨v,raw,_,origin,_⟩ := actual_raw_six_unit_origin_of_rank_debit strict ho debit
  have z := mem_ghostSpace.mp raw 0
  rwa [origin,mul_one] at z

/-- Under a positive raw origin rank debit, any actual nonzero-weight
coordinate at which the whole pure sextic vanishes is a root of the
fixed shifted Legendre polynomial. Neither last-active status nor
any minimum pure rank is needed. -/
theorem actual_raw_six_origin_debit_forces_living_root
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (debit : WidthGhostRank A b 6 <
      finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K)))
    {i : Fin 18} (live : b i≠0)
    (vanish : ∀ v∈zeroSpace A 6,v i=0) :
    (minimumLegendreSix K).eval (nodes A i)=0 := by
  obtain ⟨v,raw,_,_,model⟩ := actual_raw_six_unit_origin_of_rank_debit strict ho debit
  have v0 := (mul_eq_zero.mp (mem_ghostSpace.mp raw i)).resolve_left live
  have z := vanish _ model
  simpa only [Pi.sub_apply,evalNodes_apply,v0,zero_sub,neg_eq_zero] using z

/-- A single non-Legendre living clock with vanishing pure sextic
evaluation eliminates the numerical raw origin debit. -/
theorem actual_raw_six_origin_free_at_living_nonroot
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {i : Fin 18} (live : b i≠0)
    (vanish : ∀ v∈zeroSpace A 6,v i=0)
    (nonroot : (minimumLegendreSix K).eval (nodes A i)≠0) :
    (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b := by
  have inc : (zeroSpace A 6⊓ghostSpace b : Submodule K (Fin 18→K))≤
      ghostSpace b⊓treeSpace A 6 :=
    le_inf inf_le_right (inf_le_left.trans (zeroSpace_le_treeSpace A 6))
  have cap : finrank K (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))≤
      WidthGhostRank A b 6 := by
    by_contra! debit
    exact nonroot (actual_raw_six_origin_debit_forces_living_root strict ho debit live vanish)
  exact (Submodule.eq_of_le_of_finrank_le inc cap).symm

/-- If the original pure sextic is entirely raw, any original living
clock outside the Legendre roots eliminates the origin debit. -/
theorem actual_entirely_raw_six_origin_free_at_living_nonroot
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (entire : zeroSpace A 6≤ghostSpace b)
    {i : Fin 18} (live : b i≠0)
    (nonroot : (minimumLegendreSix K).eval (nodes A i)≠0) :
    (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b :=
  actual_raw_six_origin_free_at_living_nonroot strict ho live
    (fun _ hv=>(mul_eq_zero.mp (mem_ghostSpace.mp (entire hv) i)).resolve_left live) nonroot

/-- Either endpoint clock suffices, including a living clock one whose
coordinate vector is not known to belong to the tree space. -/
theorem actual_entirely_raw_six_origin_free_at_living_endpoint
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    (entire : zeroSpace A 6≤ghostSpace b)
    {i : Fin 18} (live : b i≠0) (clock : nodes A i=0 ∨ nodes A i=1) :
    (ghostSpace b⊓treeSpace A 6 : Submodule K (Fin 18→K))=zeroSpace A 6⊓ghostSpace b := by
  apply actual_entirely_raw_six_origin_free_at_living_nonroot strict ho entire live
  rcases clock with z|o
  · rw [z,minimum_legendre_six_eval]
    norm_num
  · rw [o,minimum_legendre_six_eval]
    norm_num

#print axioms actual_raw_six_origin_debit_forces_zero_origin_weight
#print axioms actual_raw_six_origin_debit_forces_living_root
#print axioms actual_raw_six_origin_free_at_living_nonroot
#print axioms actual_entirely_raw_six_origin_free_at_living_nonroot
#print axioms actual_entirely_raw_six_origin_free_at_living_endpoint

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
