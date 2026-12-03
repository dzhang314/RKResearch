module

public import RKCert.ReviewedNative.SDIRK8LostTallControls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def u3 (g : K) (t : Tall K) := -t.c*g^2+t.d*(1-3*g)-2*t.e

set_option maxHeartbeats 1600000 in
theorem single3 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (oneSite 3)) z 0=u3 g (origins g z)-c 3*(origins g z).d := by
  change scan [.hop g,.hop g,.hop g,.mark (c 3),.hop g] z 0=_
  norm_num [scan,bump,origins,u3]
  ring

theorem single_zero3 [CharZero K] {g : K} {c : Fin 4→K} {z : ℕ→K} {q : Fin 4}
    (l : LegalZeros g z c q) (ok : q≠3) : u3 g (origins g z)-c 3*(origins g z).d=0 := by
  rw [←single3]
  exact l _ (by simp [oneSite,ok])

end RKResearch.Certified.Graded.DepthEight.LostHead
