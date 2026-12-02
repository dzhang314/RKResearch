module

public import RKCert.ReviewedNative.ClockBlockDetection
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Independent genuine quotient charges on distinct original clock fibres -/
namespace RKResearch.Certified.Graded

open Module RKCert.Endpoint
open scoped Classical BigOperators

noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {c : Fin s→K} {U V : Submodule K (Fin s→K)}

/-- One actual localized vector outside the core at each distinct clock
uses one quotient dimension. The vectors need not be projections of one
common head, so the same budget can combine a physical origin coordinate
with several genuine raw head projections. -/
theorem card_clock_block_debits_add_core_le
    (below : U≤V) (stable : U.map (diag c)≤U)
    (J : Finset K) (v : J→Fin s→K) (inside : ∀ a,v a∈V)
    (outside : ∀ a,v a∉U) (localize : ∀ (a : J) (i : Fin s),c i≠(a:K) → v a i=0) :
    J.card+finrank K U≤finrank K V := by
  let B : Submodule K V := U.comap V.subtype
  let e (a : J) : V := ⟨v a,inside a⟩
  let L := Fintype.linearCombination K e
  let Q := B.mkQ.comp L
  have eval (x : J→K) : (L x:Fin s→K)=∑ a : J,x a•v a := by
    change V.subtype (∑ a : J,x a•e a)=_
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _=>V.subtype.map_smul (x a) (e a))
  have restriction (x : J→K) (a : J) : blockMask c a (L x:Fin s→K)=x a•v a := by
    rw [eval]
    funext i
    by_cases equal : c i=(a:K)
    · simp only [blockMask,ite_eq_left equal,Finset.sum_apply]
      refine Finset.sum_eq_single a ?_ ?_
      · intro j _ jne
        have distinct : c i≠(j:K) := fun eij=>jne (Subtype.ext (eij.symm.trans equal))
        simp only [Pi.smul_apply,localize j i distinct,smul_zero]
      · simp
    · simp only [blockMask,ite_eq_right equal,Pi.smul_apply,localize a i equal,smul_zero]
  have detected (x : J→K) (zero : Q x=0) : x=0 := by
    have bx : L x∈B := (Submodule.Quotient.mk_eq_zero B).mp zero
    have u : (L x:Fin s→K)∈U := bx
    have mask := clock_mask_invariant (fun z hz=>stable (Submodule.mem_map_of_mem hz))
    funext a
    change x a=0
    have yes := mask (a:K) (L x:Fin s→K) u
    rw [restriction] at yes
    by_contra nz
    exact outside a ((U.smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr nz)).mp yes)
  have inj : Function.Injective Q := fun x y eq=>sub_eq_zero.mp
    (detected (x-y) (by rw [map_sub,eq,sub_self]))
  have leQ := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at leQ
  change J.card≤finrank K (V⧸B) at leQ
  have balanced := B.finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe below).finrank_eq] at balanced
  change finrank K (V⧸B)+finrank K U=finrank K V at balanced
  omega

#print axioms card_clock_block_debits_add_core_le

end
end RKResearch.Certified.Graded
end
