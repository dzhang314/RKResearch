module

public import ERKActualStableLiteralFixedPreparation

@[expose] public section

/-! # Original living origin: no forward-mark premises -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse Reverse.TwoNode RKCert.OneEscape FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- With a living literal original origin, the aligned stable
exact-six literal zero-numerator chart fails without assuming
any independent model opening or foreign head marks. The paid
stage shape and grade-seven room remain literal hypotheses. -/
theorem actual_stable_literal_fixed_living_origin_false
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
    (originLive : b (0:Fin 18)≠0) : False := by
  have prep := actual_stable_literal_fixed_preparation strict ho aligned room twelve
    u3 stable raw five six gain sameRaw live unit axis uU marker
  have zero := actual_stable_living_origin_zero_fibre strict prep.grid originLive
    prep.quartic prep.counts prep.first U
  exact actual_stable_literal_fixed_finish strict ho prep zero

#print axioms actual_stable_literal_fixed_living_origin_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
