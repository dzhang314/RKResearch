module

public import RKCert.ReviewedNative.SDIRK8LostTallControls
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def u1 (g : K) (t : Tall K) := -3*t.c*g^2+t.d*(1-7*g)-4*t.e

set_option maxHeartbeats 1600000 in
theorem single1 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (oneSite 1)) z 0=u1 g (origins g z)-c 1*(origins g z).d := by
  change scan [.hop g,.mark (c 1),.hop g,.hop g,.hop g] z 0=_
  norm_num [scan,bump,origins,u1]
  ring

theorem single_zero1 [CharZero K] {g : K} {c : Fin 4→K} {z : ℕ→K} {q : Fin 4}
    (l : LegalZeros g z c q) (ok : q≠1) : u1 g (origins g z)-c 1*(origins g z).d=0 := by
  rw [←single1]
  exact l _ (by simp [oneSite,ok])

end RKResearch.Certified.Graded.DepthEight.LostHead
