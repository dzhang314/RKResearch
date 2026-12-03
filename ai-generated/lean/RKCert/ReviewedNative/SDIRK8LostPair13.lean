module

public import RKCert.ReviewedNative.SDIRK8LostSingle1
public import RKCert.ReviewedNative.SDIRK8LostSingle3
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def v13 (g : K) (t : Tall K) := t.a*g^4+3*t.b*g^2*(3*g-1)+t.c*(23*g^2-8*g+1)+t.d*(23*g-5)+8*t.e
def x13 (g : K) (t : Tall K) := -t.b*g^2+t.c*(1-3*g)-2*t.d
def y13 (g : K) (t : Tall K) := -2*t.b*g^2+t.c*(1-5*g)-3*t.d

set_option maxHeartbeats 2400000 in
theorem pair13 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (twoSites 1 3)) z 0=v13 g (origins g z)-c 1*x13 g (origins g z)-
      c 3*y13 g (origins g z)+c 1*c 3*(origins g z).c := by
  change scan [.hop g,.mark (c 1),.hop g,.mark (c 3),.hop g] z 0=_
  norm_num [scan,bump,origins,v13,x13,y13]
  ring

set_option maxHeartbeats 2400000 in
theorem contraction13 (g : K) (t : Tall K) (base : t.e=0) :
    t.d^2*v13 g t-t.d*(u1 g t*x13 g t+u3 g t*y13 g t)+u1 g t*u3 g t*t.c=
      1*(g^2*rTest g t+1*(g^4*sTest t)) := by
  simp only [u1,u3,v13,x13,y13,sTest,rTest,base]
  ring

theorem control13 [CharZero K] {g : K} {z : ℕ→K} {c : Fin 4→K} {q : Fin 4}
    (l : LegalZeros g z c q) (base : (origins g z).e=0) (a : q≠1) (b : q≠3) :
    1*(g^2*rTest g (origins g z)+1*(g^4*sTest (origins g z)))=0 := by
  rw [←contraction13 _ _ base]
  apply remove_two_clocks (single_zero1 l a) (single_zero3 l b)
  rw [←pair13]
  exact l _ (by simp [twoSites,a,b])

end RKResearch.Certified.Graded.DepthEight.LostHead
