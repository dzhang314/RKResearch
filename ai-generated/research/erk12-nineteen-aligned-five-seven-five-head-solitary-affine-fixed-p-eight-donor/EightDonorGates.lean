module
public import Init

@[expose] public section

namespace ERK12.FiveHeadAffineFixedPEightDonor

structure Triple where
  a : Int
  b : Int
  c : Int
deriving DecidableEq

def add (a b : Triple) : Triple := ⟨a.a+b.a,a.b+b.b,a.c+b.c⟩

def sub (a b : Triple) : Triple :=
  ⟨(a.a-b.a)%479,(a.b-b.b)%479,(a.c-b.c)%479⟩

-- Reduction modulo X^3 + h.c*X^2 + h.b*X + h.a.
def mulX (h u v : Triple) : Triple :=
  let r4 := u.c*v.c
  let r3 := u.b*v.c+u.c*v.b-h.c*r4
  ⟨(u.a*v.a-h.a*r3)%479,
   (u.a*v.b+u.b*v.a-h.a*r4-h.b*r3)%479,
   (u.a*v.c+u.b*v.b+u.c*v.a-h.b*r4-h.c*r3)%479⟩

structure PairPoly where
  a : Triple
  b : Triple
deriving DecidableEq

-- Elements A(X) + Y B(X) of the ordered-root algebra.
def mul (h : Triple) (u v : PairPoly) : PairPoly :=
  let r0 := mulX h u.a v.a
  let r1 := add (mulX h u.a v.b) (mulX h u.b v.a)
  let r2 := mulX h u.b v.b
  ⟨sub r0 (mulX h r2 ⟨h.b,h.c,1⟩),
   sub r1 (mulX h r2 ⟨h.c,1,0⟩)⟩

def one : PairPoly := ⟨⟨1,0,0⟩,⟨0,0,0⟩⟩

theorem firstResidualUnit :
    mul ⟨157,434,453⟩ ⟨⟨261,376,74⟩,⟨221,249,110⟩⟩
      ⟨⟨233,394,205⟩,⟨447,2,260⟩⟩ = one := by decide

theorem secondResidualUnit :
    mul ⟨339,434,6⟩ ⟨⟨11,393,246⟩,⟨30,235,36⟩⟩
      ⟨⟨141,376,376⟩,⟨63,288,432⟩⟩ = one := by decide

theorem thirdResidualUnit :
    mul ⟨58,215,252⟩ ⟨⟨423,460,306⟩,⟨459,384,234⟩⟩
      ⟨⟨212,337,139⟩,⟨277,413,422⟩⟩ = one := by decide

theorem fourthResidualUnit :
    mul ⟨467,248,162⟩ ⟨⟨209,52,473⟩,⟨216,220,0⟩⟩
      ⟨⟨116,139,39⟩,⟨317,107,251⟩⟩ = one := by decide

theorem fifthResidualUnit :
    mul ⟨341,374,425⟩ ⟨⟨446,473,347⟩,⟨254,276,159⟩⟩
      ⟨⟨441,458,85⟩,⟨18,198,299⟩⟩ = one := by decide

theorem determinantProducts :
    ((200*161*41*101*49 : Int)%479 = 109) ∧
    ((308*128*40*442*216 : Int)%479 = 1) ∧
    ((27*238*28*112*234 : Int)%479 = 162) := by decide

theorem paidGrades :
    4 + 1 = 5 ∧ 3 + 1 = 4 ∧ 4 + 1 ≤ 5 ∧ 3 + 1 + 1 = 5 := by decide

theorem compensatedFourthPair (t τ : Int) :
    (-4)*(4+10*τ)*t^5 + 36*τ*t^5 = -4*(τ+4)*t^5 := by grind

end ERK12.FiveHeadAffineFixedPEightDonor
