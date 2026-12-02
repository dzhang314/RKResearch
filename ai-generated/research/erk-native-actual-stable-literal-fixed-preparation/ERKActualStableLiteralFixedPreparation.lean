module

public import ERKActualFixedStableOriginFrame
public import ERKActualStableLiteralFixedData
public import ERKActualLocalizedLowRows
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Data common to both original origin cases -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse Reverse.TwoNode RKCert.OneEscape RKCert.Endpoint FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

structure StableLiteralFixedPreparation
    (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (U : Submodule K (Fin 18→K)) (w : Fin 18→K) (t : Fin 18) : Prop where
  grid : FixedLobattoGrid A b t
  lowCore : U≤zeroSpace A 4
  quartic : w∈zeroSpace A 4
  headFive : (physicalWeightedClocks (nodes A) (fun i=>b i*w i)).card=5
  counts : ∀ a∈physicalWeightedClocks (nodes A) b,
    (physicalLivingClockSlice (nodes A) b a).card=
      (if a∈physicalWeightedClocks (nodes A) (fun i=>b i*w i) then 2 else 1)
  first : ∀ a,physicalClockPool (nodes A) (fun i=>b i*w i) a=0
  localized : ∃ a : K,a≠0 ∧ LocalizedLowRows (mat A.transpose) (reflectedClock A) b
      (lowNormalizedResidual A b 1) (mat A.transpose (lowNormalizedResidual A b 1)) a ∧
    ∃ i : Fin 18,b i≠0 ∧ reflectedClock A i=a ∧
      ∀ j,i<j → reflectedClock A j*b j=0

/-- The fixed-grid living census, quartic head and truly paid
low backward normalization require no forward chronology. -/
theorem actual_stable_literal_fixed_preparation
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
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i) :
    StableLiteralFixedPreparation A b U w t := by
  have D := actual_stable_literal_fixed_data strict ho aligned room twelve
    u3 stable raw five six gain sameRaw live unit axis uU marker
  obtain ⟨a,loc⟩ := D.singleton
  obtain ⟨a0,rows,i,_,ib,iy,greatest⟩ :=
    actual_localized_low_reverse_rows strict ho D.backBand loc
  exact ⟨D.grid,D.lowCore,D.quartic,D.headFive,D.counts,D.first,a,a0,rows,i,ib,iy,greatest⟩

/-- Either original origin case can supply this identical strict
reverse-prefix contradiction. -/
theorem actual_stable_literal_fixed_finish
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K} {t : Fin 18}
    (prep : StableLiteralFixedPreparation A b U w t) (zero : ActualStableZeroFibre A b U) : False := by
  obtain ⟨a,a0,rows,i,ib,iy,greatest⟩ := prep.localized
  have frame := actual_fixed_stable_origin_frame strict ho prep.grid prep.lowCore zero ib iy greatest
  exact fixed_lobatto_low_reverse_prefix_false Fin.revPerm (mat A.transpose) (causal_transpose strict)
    (reflectedClock A) b (lowNormalizedResidual A b 1) (mat A.transpose (lowNormalizedResidual A b 1))
    a0 rows (0:Fin 18) frame

#print axioms actual_stable_literal_fixed_preparation
#print axioms actual_stable_literal_fixed_finish

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
