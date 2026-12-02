module

public import Init

/-! Polynomial Bezout receipts on the complete joint residue fields only. -/
@[expose] public section
namespace RKCert.Portable.SDIRK9ThirdSignedZeroSecondCollision
def value (f : List Nat) (x p : Nat) : Nat := f.foldr (fun a v => (a+x*v)%p) 0
def check (p n : Nat) (f g a b : List Nat) : Bool :=
  (List.range n).all fun x => (value f x p*value a x p+value g x p*value b x p)%p == 1
def f0 : List Nat := [92, 135, 28, 219, 39, 171, 1]
def g0 : List Nat := [223, 101, 151, 98, 20, 106]
def a0 : List Nat := [153, 181, 95, 156, 64]
def b0 : List Nat := [126, 87, 143, 83, 160, 228]
theorem phase0 : check 233 11 f0 g0 a0 b0 = true := by decide
def f1 : List Nat := [183, 71, 60, 87, 99, 88, 1]
def g1 : List Nat := [122, 37, 72, 202, 34, 95]
def a1 : List Nat := [194, 43, 28, 21, 45]
def b1 : List Nat := [154, 49, 194, 212, 21, 208]
theorem phase1 : check 233 11 f1 g1 a1 b1 = true := by decide
def f2 : List Nat := [2, 1]
def g2 : List Nat := [883]
def a2 : List Nat := []
def b2 : List Nat := [8]
theorem phase2 : check 1009 1 f2 g2 a2 b2 = true := by decide
def f3 : List Nat := [700, 981, 169, 678, 65, 1]
def g3 : List Nat := [454, 465, 143, 772, 441]
def a3 : List Nat := [985, 637, 753, 735]
def b3 : List Nat := [986, 789, 91, 834, 671]
theorem phase3 : check 1009 9 f3 g3 a3 b3 = true := by decide
def f4 : List Nat := [609, 595, 73, 684, 741, 327, 1]
def g4 : List Nat := [200, 292, 763, 464, 338, 919]
def a4 : List Nat := [232, 435, 15, 700, 434]
def b4 : List Nat := [15, 57, 781, 620, 523, 386]
theorem phase4 : check 1009 11 f4 g4 a4 b4 = true := by decide
end RKCert.Portable.SDIRK9ThirdSignedZeroSecondCollision
end
