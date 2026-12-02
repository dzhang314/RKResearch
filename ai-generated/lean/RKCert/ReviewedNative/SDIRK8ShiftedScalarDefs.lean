module

public import RKCert.ReviewedNative.GradedShiftedWordPrograms

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords
variable {K : Type*} [Field K]

def L (g : K) : K := 1-56*g+1176*g^2-11760*g^3+58800*g^4-141120*g^5+141120*g^6-40320*g^7
def M (g : K) : K := 1-42*g+630*g^2-4200*g^3+12600*g^4-15120*g^5+5040*g^6
def P (g : K) : K := 8-336*g+4480*g^2-22848*g^3+40320*g^4-13440*g^5
def asix (g : K) (r : ℕ) : K := 6*g+(r:K)*(1-2*g)
def alpha (g : K) (r : ℕ) : K := asix g r/6

variable [CharZero K]

theorem L_disjoint_M (g : K) (hL : L g=0) : M g≠0 := by
  intro hM
  have B : (-1715+48104*g-430416*g^2+1501920*g^3-1940400*g^4+665280*g^5)*L g+
      (1716-72072*g+1032976*g^2-6346368*g^3+17115840*g^4-18184320*g^5+5322240*g^6)*M g=(1:K) := by
    unfold L M
    ring
  rw [hL,hM] at B
  norm_num at B

theorem L_disjoint_P (g : K) (hL : L g=0) : P g≠0 := by
  intro hP
  have B : (181426994+784194712*g-28693981008*g^2+79469957280*g^3-28892367840*g^4)*L g+
      (-22588435+223250349*g+4432380750*g^2-62743327500*g^3+231290010000*g^4-281748423600*g^5+86677103520*g^6)*P g=(719514:K) := by
    unfold L P
    ring
  rw [hL,hP] at B
  norm_num at B

end RKResearch.Certified.Graded.ShiftedWords
