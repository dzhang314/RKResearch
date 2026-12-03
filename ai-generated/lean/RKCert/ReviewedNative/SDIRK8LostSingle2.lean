module

public import RKCert.ReviewedNative.SDIRK8LostTallControls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def u2 (g : K) (t : Tall K) := -2*t.c*g^2+t.d*(1-5*g)-3*t.e

set_option maxHeartbeats 1600000 in
theorem single2 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (oneSite 2)) z 0=u2 g (origins g z)-c 2*(origins g z).d := by
  change scan [.hop g,.hop g,.mark (c 2),.hop g,.hop g] z 0=_
  norm_num [scan,bump,origins,u2]
  ring

theorem single_zero2 [CharZero K] {g : K} {c : Fin 4→K} {z : ℕ→K} {q : Fin 4}
    (l : LegalZeros g z c q) (ok : q≠2) : u2 g (origins g z)-c 2*(origins g z).d=0 := by
  rw [←single2]
  exact l _ (by simp [oneSite,ok])

end RKResearch.Certified.Graded.DepthEight.LostHead
