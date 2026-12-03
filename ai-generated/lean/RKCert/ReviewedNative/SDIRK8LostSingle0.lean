module

public import RKCert.ReviewedNative.SDIRK8LostTallControls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def u0 (g : K) (t : Tall K) := -4*t.c*g^2+t.d*(1-9*g)-5*t.e

set_option maxHeartbeats 1600000 in
theorem single0 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (oneSite 0)) z 0=u0 g (origins g z)-c 0*(origins g z).d := by
  change scan [.mark (c 0),.hop g,.hop g,.hop g,.hop g] z 0=_
  norm_num [scan,bump,origins,u0]
  ring

theorem single_zero0 [CharZero K] {g : K} {c : Fin 4→K} {z : ℕ→K} {q : Fin 4}
    (l : LegalZeros g z c q) (ok : q≠0) : u0 g (origins g z)-c 0*(origins g z).d=0 := by
  rw [←single0]
  exact l _ (by simp [oneSite,ok])

end RKResearch.Certified.Graded.DepthEight.LostHead
