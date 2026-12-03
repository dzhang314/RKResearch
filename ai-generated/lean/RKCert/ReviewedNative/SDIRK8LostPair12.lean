module

public import RKCert.ReviewedNative.SDIRK8LostSingle1
public import RKCert.ReviewedNative.SDIRK8LostSingle2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

def v12 (g : K) (t : Tall K) := 2*t.a*g^4+4*t.b*g^2*(4*g-1)+t.c*(38*g^2-10*g+1)+6*t.d*(6*g-1)+12*t.e
def x12 (g : K) (t : Tall K) := -2*t.b*g^2+t.c*(1-5*g)-3*t.d
def y12 (g : K) (t : Tall K) := -2*t.b*g^2+t.c*(1-5*g)-3*t.d

set_option maxHeartbeats 2400000 in
theorem pair12 [CharZero K] (g : K) (c : Fin 4→K) (z : ℕ→K) :
    scan (five g c (twoSites 1 2)) z 0=v12 g (origins g z)-c 1*x12 g (origins g z)-
      c 2*y12 g (origins g z)+c 1*c 2*(origins g z).c := by
  change scan [.hop g,.mark (c 1),.mark (c 2),.hop g,.hop g] z 0=_
  norm_num [scan,bump,origins,v12,x12,y12]
  ring

set_option maxHeartbeats 2400000 in
theorem contraction12 (g : K) (t : Tall K) (base : t.e=0) :
    t.d^2*v12 g t-t.d*(u1 g t*x12 g t+u2 g t*y12 g t)+u1 g t*u2 g t*t.c=
      2*(g^2*rTest g t+1*(g^4*sTest t)) := by
  simp only [u1,u2,v12,x12,y12,sTest,rTest,base]
  ring

theorem control12 [CharZero K] {g : K} {z : ℕ→K} {c : Fin 4→K} {q : Fin 4}
    (l : LegalZeros g z c q) (base : (origins g z).e=0) (a : q≠1) (b : q≠2) :
    2*(g^2*rTest g (origins g z)+1*(g^4*sTest (origins g z)))=0 := by
  rw [←contraction12 _ _ base]
  apply remove_two_clocks (single_zero1 l a) (single_zero2 l b)
  rw [←pair12]
  exact l _ (by simp [twoSites,a,b])

end RKResearch.Certified.Graded.DepthEight.LostHead
