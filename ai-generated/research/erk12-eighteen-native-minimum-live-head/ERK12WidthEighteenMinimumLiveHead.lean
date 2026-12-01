module
public import ERK12WidthEighteenMinimumForwardFrame
public import ERK12WidthEighteenGhostIngress
public import RKCert.ReviewedNative.ClockHeadFibers

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module RKCert.OneEscape
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Exact one-head geometry of the actual minimum forward chart,
with actual clock fibres taken modulo the true invariant quintic. -/
structure MinimumLiveHead (A : Matrix (Fin 18) (Fin 18) K) (r : ℕ)
    (U : Submodule K (Fin 18→K)) (w : Fin 18→K) : Prop where
  lengthLower : 2≤r
  lengthUpper : r≤5
  stable : U.map (diag (nodes A))≤U
  inside : U≤zeroSpace A 5
  maximal : ∀ V : Submodule K (Fin 18→K),
    V.map (diag (nodes A))≤V → V≤zeroSpace A 5 → V≤U
  rank : finrank K U+r=5
  five : zeroSpace A 5=chain (diag (nodes A)) U w r
  six : zeroSpace A 6=chain (diag (nodes A)) U w (r+1)
  labels : r+2≤(HeadFiber.escapeSites (nodes A) w U).card
  localized : ∀ {v : Fin 18→K}, v∈zeroSpace A 6 →
    ∀ {a : K}, (∀i,nodes A i≠a → v i=0) → v∈U

/-- A genuine width-18 rank-six sextic lies in the *nonstable* full
pure chart. Its maximal quintic core has rank at most three; the
head has at least r+2 actual effective clock blocks. -/
theorem actual_minimum_live_head
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6) :
    ∃ (r : ℕ) (U : Submodule K (Fin 18→K)) (w : Fin 18→K),
      MinimumLiveHead A r U w := by
  obtain ⟨escape,full⟩ := actual_minimum_quintic_clock_spread_exact strict ho f6
  have f5 := actual_width18_quintic_pure_rank_five strict ho
  have room : finrank K (sharpForwardClockSpread A)≤finrank K (zeroSpace A 5)+1 := by
    rw [←full]
    change WidthPureRank A 6≤WidthPureRank A 5+1
    omega
  obtain ⟨r,U,w,rp,stable,lo,maximal,head,_,_,dimension⟩ := single_head room escape
  change WidthPureRank A 5=finrank K U+r at dimension
  have six : zeroSpace A 6=chain (diag (nodes A)) U w (r+1) := by
    rw [full]
    unfold sharpForwardClockSpread
    rw [head]
    exact clock_chain_next stable rp
  have sep : PolySeparated A 5 :=
    PolySeparated.of_coeff (explicit_coeff_separated strict ho (q:=5) (by decide))
  have gain := clock_invariant_outgoing strict sep lo stable
  change finrank K U+3≤WidthPureRank A 6 at gain
  have notSix := actual_flat_six_clock_escape strict ho
    (by omega : WidthPureRank A 6≤WidthPureRank A 5+1)
  rw [six] at notSix
  have enough := HeadFiber.more_escape_sites stable (Nat.succ_pos r) notSix
  refine ⟨r,U,w,⟨by omega,by omega,stable,lo,maximal,by omega,head,six,by omega,?_⟩⟩
  intro v hv a atA
  rw [six] at hv
  exact HeadFiber.localized_mem stable enough hv atA

#print axioms actual_minimum_live_head

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
