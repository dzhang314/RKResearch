module

public import RKCert.ReviewedNative.SDIRK8LostSingle2
public import RKCert.ReviewedNative.SDIRK8LostSingle3
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def v23 (g : K) (t : Tall K) := 2*t.b*g^2*(2*g-1)+t.c*(14*g^2-6*g+1)+4*t.d*(4*g-1)+6*t.e
def x23 (g : K) (t : Tall K) := -t.b*g^2+t.c*(1-3*g)-2*t.d
def y23 (g : K) (t : Tall K) := -t.b*g^2+t.c*(1-3*g)-2*t.d

set_option maxHeartbeats 2400000 in
theorem pair23 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (twoSites 2 3)) z 0=v23 g (origins g z)-c 2*x23 g (origins g z)-
      c 3*y23 g (origins g z)+c 2*c 3*(origins g z).c := by
  change scan [.hop g,.hop g,.mark (c 2),.mark (c 3),.hop g] z 0=_
  norm_num [scan,bump,origins,v23,x23,y23]
  ring

set_option maxHeartbeats 2400000 in
theorem contraction23 (g : K) (t : Tall K) (base : t.e=0) :
    t.d^2*v23 g t-t.d*(u2 g t*x23 g t+u3 g t*y23 g t)+u2 g t*u3 g t*t.c=
      1*(g^2*rTest g t+0*(g^4*sTest t)) := by
  simp only [u2,u3,v23,x23,y23,sTest,rTest,base]
  ring

theorem control23 [CharZero K] {g : K} {z : ℕ→K} {c : Fin 4→K} {q : Fin 4}
    (l : LegalZeros g z c q) (base : (origins g z).e=0) (a : q≠2) (b : q≠3) :
    1*(g^2*rTest g (origins g z)+0*(g^4*sTest (origins g z)))=0 := by
  rw [←contraction23 _ _ base]
  apply remove_two_clocks (single_zero2 l a) (single_zero3 l b)
  rw [←pair23]
  exact l _ (by simp [twoSites,a,b])

end RKResearch.Certified.Graded.DepthEight.LostHead
