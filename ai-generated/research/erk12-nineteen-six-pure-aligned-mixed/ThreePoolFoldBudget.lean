module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ThreePoolFoldBudget

/-- A target can use only contributors at or before its latest representative. -/
theorem stillStrict (source contributor target : Nat)
    (hOld : source < contributor) (hLatest : contributor ≤ target) :
    source < target :=
  Nat.lt_of_lt_of_le hOld hLatest

/-- Only the terminal follows the protected penultimate. Its different
clock rules it out as a competing representative on that fibre. -/
theorem protectedLatestOnOwnFibre {K : Type} (clock : Nat → K)
    (s i : Nat) (hTwo : 1 ≤ s) (hi : s - 1 < i) (hBound : i ≤ s)
    (hDistinct : clock (s - 1) ≠ clock s) :
    clock (s - 1) ≠ clock i := by
  have hIndex : i = s := by omega
  simpa [hIndex] using hDistinct

theorem terminalDebitsHPools (possible pools : Nat)
    (hSucc : possible ≤ 5) (hTerminal : pools + 1 ≤ possible) :
    pools ≤ 4 := by omega

theorem unitRetainedConfigurations (rank : Nat) (hTerminal : 1 ≤ rank)
    (hNoMarker : rank ≤ 2) : rank = 1 ∨ rank = 2 := by
  omega

theorem originalRevealsAfterLivingOrRawFold
    (r d early core : Nat) (hr : r ≤ 6)
    (hStage : early + d + 6 = 19) (hCore : core + d ≤ 6 - r) :
    6 + r ≤ early - core - 1 := by
  omega

theorem neutralPairConstant : (1 : Int) - 1 = 0 := by decide

end RKCert.Research.ERK12.ThreePoolFoldBudget
