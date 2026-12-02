module

public import ERKActualStableLiteralFixedData
public import ERKActualSingleClockReverseRoom
public import ERKActualStableRawOriginMixedExit
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # The stable exact-six literal raw origin, with no model loudness -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse RKCert.OneEscape FixedLobattoDoubling
open scoped Matrix Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

omit [CharZero K] in
private theorem original_to_reflected_weighted_labels (u : Fin 18→K) :
    physicalWeightedClocks (reflectedClock A) u=
      (physicalWeightedClocks (nodes A) u).image (fun x : K=>1-x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,iy,hi⟩ := mem_physical_weighted_clocks.mp hy
    exact Finset.mem_image.mpr ⟨nodes A i,mem_physical_weighted_clocks.mpr ⟨i,rfl,hi⟩,iy⟩
  · intro hy
    obtain ⟨x,hx,xY⟩ := Finset.mem_image.mp hy
    obtain ⟨i,ix,hi⟩ := mem_physical_weighted_clocks.mp hx
    exact mem_physical_weighted_clocks.mpr
      ⟨i,(congrArg (fun z : K=>1-z) ix).trans xY,hi⟩

/-- The original raw-origin branch of the fixed literal zero-numerator
chart uses two actual localized foreign raw blocks and no forward
model opening. On width eighteen, twelve original nonzero weights
and a three-dimensional raw core imply the displayed raw rank cap;
it is retained as a direct reusable input here. No reverse-repeat
chronology or numerical ordering of the clocks is assumed. -/
theorem actual_stable_literal_fixed_raw_origin_false
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b)
    (aligned : firstSeed A b=0) (room : 15≤finrank K (treeSpace A 7))
    (twelve : (physicalWeightSites b).card=12)
    (bo : b (0:Fin 18)=0)
    {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (u3 : finrank K U=3) (stable : U.map (diag (nodes A))≤U)
    (raw : U≤(diag b).ker)
    (budget : finrank K (diag b).ker≤finrank K U+3)
    (five : zeroSpace A 5=chain (diag (nodes A)) U w 2)
    (six : zeroSpace A 6=chain (diag (nodes A)) U w 3)
    (gain : zeroSpace A 5<zeroSpace A 6)
    (sameRaw : zeroSpace A 6 ⊓ (diag b).ker≤U)
    {t : Fin 18} (live : b t≠0) (unit : nodes A t=1)
    (axis : coordinate (K:=K) t∈treeSpace A 6)
    {u : Fin 18→K} (uU : u∈U)
    (marker : ∀ i,nodes A i*interiorQuintic (nodes A i)=coordinate (K:=K) t i+u i)
    (P : Finset K) (two : P.card=2)
    (foreign : ∀ a∈P,a≠0 ∧ interiorQuintic a≠0)
    (v : P→Fin 18→K) (vRaw : ∀ a,v a∈(diag b).ker) (vLoud : ∀ a,v a∉U)
    (vLocal : ∀ (a : P) (i : Fin 18),nodes A i≠(a:K) → v a i=0) : False := by
  have D := actual_stable_literal_fixed_data strict ho aligned room twelve
    u3 stable raw five six gain sameRaw live unit axis uU marker
  obtain ⟨a,loc⟩ := D.singleton
  have paid := weighted_quartic_mem_actual_low_third ho D.backBand D.quartic
  obtain ⟨g8,α,β,γ,split⟩ := actual_single_clock_reverse_companion_expansion ho D.backBand loc paid
  have inj : Function.Injective (fun x : K=>1-x) := by
    intro x y eq
    linear_combination -eq
  have count : (physicalWeightedClocks (reflectedClock A) (fun i=>b i*w i)).card=5 := by
    rw [original_to_reflected_weighted_labels,Finset.card_image_of_injective _ inj]
    exact D.headFive
  have scores : ∀ a∈physicalWeightedClocks (reflectedClock A) (fun i=>b i*w i),
      physicalClockPool (reflectedClock A) (fun i=>b i*w i^2) a≠0 := by
    intro v hv
    obtain ⟨i,iy,hi⟩ := mem_physical_weighted_clocks.mp hv
    have ic : nodes A i=1-v := by
      change 1-nodes A i=v at iy
      linear_combination -iy
    have loc := D.second (1-v) (mem_physical_weighted_clocks.mpr ⟨i,ic,hi⟩)
    change physicalClockPool (fun i=>1-nodes A i) (fun i=>b i*w i^2) v≠0
    rwa [physical_reflected_pool]
  exact actual_raw_origin_contradiction_of_paid_mixed_companion strict ho bo stable
    D.lowCore raw budget D.quartic g8 α (fun x=>β+γ*x) split D.mixed count scores
    live axis uU marker P two foreign v vRaw vLoud vLocal

#print axioms actual_stable_literal_fixed_raw_origin_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
