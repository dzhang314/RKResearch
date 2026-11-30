module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.OneEscapeQuietTail

theorem degrees :
    1+4+6=11 ∧ 4+6≤11 ∧ 5+(1+5)=11 ∧
      4+(1+2+4)=11 ∧ 5+5≤11 := by decide

theorem literalMarkerReveals (active later origin : Nat)
    (room : 13 ≤ active) (tail : later ≤ 4) (anchor : origin ≤ 1) :
    8 ≤ active-later-origin := by omega

theorem quietUnitPositiveState (b ell p : Int) (d : Nat)
    (positive : 0 < d) (quiet : ell=0) :
    b*0^d+ell*p=0 := by
  subst ell
  cases d with
  | zero => omega
  | succ d => simp [Int.pow_succ]

theorem beforeSixTail (m k : Nat) (places : m ≤ 4) (mark : k < m) :
    k+2 ≤ 5 := by omega

end RKCert.Research.ERK12.OneEscapeQuietTail
