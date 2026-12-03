module

public import RKCert.ReviewedNative.SDIRK8LostSingle0
public import RKCert.ReviewedNative.SDIRK8LostSingle2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def v02 (g : K) (t : Tall K) := 4*t.a*g^4+5*t.b*g^2*(5*g-1)+t.c*(53*g^2-12*g+1)+t.d*(47*g-7)+15*t.e
def x02 (g : K) (t : Tall K) := -2*t.b*g^2+t.c*(1-5*g)-3*t.d
def y02 (g : K) (t : Tall K) := -3*t.b*g^2+t.c*(1-7*g)-4*t.d

set_option maxHeartbeats 2400000 in
theorem pair02 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (twoSites 0 2)) z 0=v02 g (origins g z)-c 0*x02 g (origins g z)-
      c 2*y02 g (origins g z)+c 0*c 2*(origins g z).c := by
  change scan [.mark (c 0),.hop g,.mark (c 2),.hop g,.hop g] z 0=_
  norm_num [scan,bump,origins,v02,x02,y02]
  ring

set_option maxHeartbeats 2400000 in
theorem contraction02 (g : K) (t : Tall K) (base : t.e=0) :
    t.d^2*v02 g t-t.d*(u0 g t*x02 g t+u2 g t*y02 g t)+u0 g t*u2 g t*t.c=
      2*(g^2*rTest g t+2*(g^4*sTest t)) := by
  simp only [u0,u2,v02,x02,y02,sTest,rTest,base]
  ring

theorem control02 [CharZero K] {g : K} {z : ℕ→K} {c : Fin 4→K} {q : Fin 4}
    (l : LegalZeros g z c q) (base : (origins g z).e=0) (a : q≠0) (b : q≠2) :
    2*(g^2*rTest g (origins g z)+2*(g^4*sTest (origins g z)))=0 := by
  rw [←contraction02 _ _ base]
  apply remove_two_clocks (single_zero0 l a) (single_zero2 l b)
  rw [←pair02]
  exact l _ (by simp [twoSites,a,b])

end RKResearch.Certified.Graded.DepthEight.LostHead
