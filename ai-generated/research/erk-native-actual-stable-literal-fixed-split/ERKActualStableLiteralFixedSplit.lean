module

public import ERKActualStableLiteralRawOriginExit
public import ERKActualStableLiteralLiveOriginExit
public import ERKNativeGhostRelativeRank
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Measured literal stable zero-numerator dispatcher across both origins -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse RKCert.OneEscape FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

private theorem exact_twelve_living_raw_rank_cap {U : Submodule K (Fin 18→K)}
    (u3 : finrank K U=3) (twelve : (physicalWeightSites b).card=12) :
    finrank K (diag b).ker≤finrank K U+3 := by
  have tally := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ:Finset (Fin 18))) (fun i=>b i=0)
  change (physicalZeroSites b).card+(physicalWeightSites b).card=
    (Finset.univ:Finset (Fin 18)).card at tally
  simp only [Finset.card_univ,Fintype.card_fin,twelve] at tally
  rw [finrank_ghostSpace_eq_card,u3]
  omega

/-- With original living origin there is no forward premise. If
that literal origin is raw, two distinct nonzero nonmodel original
raw blocks are sufficient. They are actual localized raw vectors
outside the core, not assumed to be shares of the chosen head.
The remaining assumptions are the guarded actual stable, exact-six
literal fixed chart, not unrestricted order twelve. -/
theorem actual_stable_literal_fixed_false_of_conditional_raw_blocks
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (aligned : firstSeed A b=0) (room : 15≤finrank K (treeSpace A 7))
    (twelve : (physicalWeightSites b).card=12)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (u3 : finrank K U=3) (stable : U.map (diag (nodes A))≤U)
    (raw : U≤(diag b).ker)
    (five : zeroSpace A 5=chain (diag (nodes A)) U w 2)
    (six : zeroSpace A 6=chain (diag (nodes A)) U w 3)
    (gain : zeroSpace A 5<zeroSpace A 6)
    (sameRaw : zeroSpace A 6 ⊓ (diag b).ker≤U)
    {t : Fin 18} (live : b t≠0) (unit : nodes A t=1)
    (axis : coordinate (K:=K) t∈treeSpace A 6)
    {u : Fin 18→K} (uU : u∈U)
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i)
    (rawBlocks : b (0:Fin 18)=0 →
      ∃ P : Finset K, P.card=2 ∧ (∀ a∈P,a≠0 ∧ interiorQuintic a≠0) ∧
        ∃ v : P→Fin 18→K, (∀ a,v a∈(diag b).ker) ∧ (∀ a,v a∉U) ∧
          ∀ (a : P) (i : Fin 18),nodes A i≠(a:K) → v a i=0) : False := by
  by_cases bo : b (0:Fin 18)=0
  · obtain ⟨P,two,foreign,v,vRaw,vLoud,vLocal⟩ := rawBlocks bo
    exact actual_stable_literal_fixed_raw_origin_false strict ho aligned room twelve bo
      u3 stable raw (exact_twelve_living_raw_rank_cap u3 twelve) five six gain sameRaw
      live unit axis uU marker P two foreign v vRaw vLoud vLocal
  · exact actual_stable_literal_fixed_living_origin_false strict ho aligned room twelve
      u3 stable raw five six gain sameRaw live unit axis uU marker bo

#print axioms actual_stable_literal_fixed_false_of_conditional_raw_blocks

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
