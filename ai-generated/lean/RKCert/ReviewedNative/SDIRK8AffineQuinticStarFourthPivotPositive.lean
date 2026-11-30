module

public import Init

/-! An ordered-ring sum of squares for the literal star fourth-calibration quadratic. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8AffineQuinticStarFourthPivotPositive

variable {R : Type u} [Lean.Grind.CommRing R]

def leg (x : R) : R := 70*x^4-140*x^3+90*x^2-20*x+1
def e (g : R) : R := -1960*g^4+1120*g^3-180*g^2+1
def f (g : R) : R := 3360*g^4-1960*g^3+360*g^2-20*g
def d (g : R) : R := 1680*g^4-840*g^3+180*g^2-20*g+1

theorem starHead (g a : R) (ha : a^2-4*a+2=0) :
    leg (g*a) = e g + a*f g := by
  have h : leg (g*a) - (e g + a*f g) = (a^2-4*a+2) *
      (70*g^4*(a^2+4*a+14)-140*g^3*(a+4)+90*g^2) := by
    unfold leg e f; grind only
  rw [ha] at h
  grind only

theorem literalSlope (g a b : R)
    (ha : a^2-4*a+2=0) (hb : b^2-4*b+2=0) :
    (a-1)*leg (g*b) - (b-1)*leg (g*a) = (a-b)*(e g + f g) := by
  rw [starHead g a ha, starHead g b hb]
  grind only

theorem actualPivot (g slope pivot : R)
    (hs : 35*slope=e g+f g) (hp : 8*pivot=8*g^4+slope) :
    280*pivot = d g := by
  calc 280*pivot = 35*(8*pivot) := by grind only
       _ = 35*(8*g^4+slope) := by rw [hp]
       _ = 280*g^4+35*slope := by grind only
       _ = 280*g^4+(e g+f g) := by rw [hs]
       _ = d g := by unfold e f d; grind only

theorem squareCompletion (g : R) :
    2304*d g = 945*((8*g-1)^2)^2+10*(72*g-11)^2+149 := by
  unfold d; grind only

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]

theorem positiveActualPivot (g p : R) (hp : 280*p=d g) : 0<p := by
  have h := squareCompletion g
  rw [← hp] at h
  have h1 : 0 ≤ ((8*g-1)^2)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have h2 : 0 ≤ (72*g-11)^2 := Lean.Grind.OrderedRing.sq_nonneg
  grind only

end RKCert.Portable.SDIRK8AffineQuinticStarFourthPivotPositive
