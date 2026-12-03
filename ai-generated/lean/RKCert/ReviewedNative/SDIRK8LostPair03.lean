module

public import RKCert.ReviewedNative.SDIRK8LostSingle0
public import RKCert.ReviewedNative.SDIRK8LostSingle3
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def v03 (g : K) (t : Tall K) := 2*t.a*g^4+2*t.b*g^2*(7*g-2)+t.c*(32*g^2-10*g+1)+6*t.d*(5*g-1)+10*t.e
def x03 (g : K) (t : Tall K) := -t.b*g^2+t.c*(1-3*g)-2*t.d
def y03 (g : K) (t : Tall K) := -3*t.b*g^2+t.c*(1-7*g)-4*t.d

set_option maxHeartbeats 2400000 in
theorem pair03 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (twoSites 0 3)) z 0=v03 g (origins g z)-c 0*x03 g (origins g z)-
      c 3*y03 g (origins g z)+c 0*c 3*(origins g z).c := by
  change scan [.mark (c 0),.hop g,.hop g,.mark (c 3),.hop g] z 0=_
  norm_num [scan,bump,origins,v03,x03,y03]
  ring

set_option maxHeartbeats 2400000 in
theorem contraction03 (g : K) (t : Tall K) (base : t.e=0) :
    t.d^2*v03 g t-t.d*(u0 g t*x03 g t+u3 g t*y03 g t)+u0 g t*u3 g t*t.c=
      1*(g^2*rTest g t+2*(g^4*sTest t)) := by
  simp only [u0,u3,v03,x03,y03,sTest,rTest,base]
  ring

theorem control03 [CharZero K] {g : K} {z : ℕ→K} {c : Fin 4→K} {q : Fin 4}
    (l : LegalZeros g z c q) (base : (origins g z).e=0) (a : q≠0) (b : q≠3) :
    1*(g^2*rTest g (origins g z)+2*(g^4*sTest (origins g z)))=0 := by
  rw [←contraction03 _ _ base]
  apply remove_two_clocks (single_zero0 l a) (single_zero3 l b)
  rw [←pair03]
  exact l _ (by simp [twoSites,a,b])

end RKResearch.Certified.Graded.DepthEight.LostHead
