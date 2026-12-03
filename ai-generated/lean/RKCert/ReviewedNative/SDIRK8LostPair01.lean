module

public import RKCert.ReviewedNative.SDIRK8LostSingle0
public import RKCert.ReviewedNative.SDIRK8LostSingle1
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def v01 (g : K) (t : Tall K) := 6*t.a*g^4+6*t.b*g^2*(6*g-1)+t.c*(74*g^2-14*g+1)+8*t.d*(8*g-1)+20*t.e
def x01 (g : K) (t : Tall K) := -3*t.b*g^2+t.c*(1-7*g)-4*t.d
def y01 (g : K) (t : Tall K) := -3*t.b*g^2+t.c*(1-7*g)-4*t.d

set_option maxHeartbeats 2400000 in
theorem pair01 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (twoSites 0 1)) z 0=v01 g (origins g z)-c 0*x01 g (origins g z)-
      c 1*y01 g (origins g z)+c 0*c 1*(origins g z).c := by
  change scan [.mark (c 0),.mark (c 1),.hop g,.hop g,.hop g] z 0=_
  norm_num [scan,bump,origins,v01,x01,y01]
  ring

set_option maxHeartbeats 2400000 in
theorem contraction01 (g : K) (t : Tall K) (base : t.e=0) :
    t.d^2*v01 g t-t.d*(u0 g t*x01 g t+u1 g t*y01 g t)+u0 g t*u1 g t*t.c=
      3*(g^2*rTest g t+2*(g^4*sTest t)) := by
  simp only [u0,u1,v01,x01,y01,sTest,rTest,base]
  ring

theorem control01 [CharZero K] {g : K} {z : ℕ→K} {c : Fin 4→K} {q : Fin 4}
    (l : LegalZeros g z c q) (base : (origins g z).e=0) (a : q≠0) (b : q≠1) :
    3*(g^2*rTest g (origins g z)+2*(g^4*sTest (origins g z)))=0 := by
  rw [←contraction01 _ _ base]
  apply remove_two_clocks (single_zero0 l a) (single_zero1 l b)
  rw [←pair01]
  exact l _ (by simp [twoSites,a,b])

end RKResearch.Certified.Graded.DepthEight.LostHead
