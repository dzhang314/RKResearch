module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.ERK10BalancedFourMarks

def p : Nat := 227
def sub (a b : Nat) : Nat := (a%p+p-b%p)%p
def inv (a : Nat) : Nat := a^225%p
def lob (x : Nat) : Nat := sub (42*x^4+56*x^2+1) (84*x^3+14*x)
def nodes : List Nat := [24,51,177,204]
def mu (k : Nat) : Nat := 2*inv ((k+1)*(k+2)*(k+3))%p
def mom (e k : Nat) : Nat := sub (mu (k+2)+e*e*mu k) (2*e*mu (k+1))
def mixed (a w e : Nat) : Nat :=
  sub ((a*a+3*a*w)*inv 6*mom e 3+inv 5*mom e 5)
    (a*a*w*inv 4*mom e 2+(3*a+2*w)*inv 8*mom e 4)

theorem split : nodes.all (fun x => lob x == 0) = true := by decide
theorem noDoubling : nodes.all (fun x => lob (x*inv 2%p) != 0) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allMixed : nodes.all (fun x => nodes.all (fun w => nodes.all (fun e =>
    if x == w || x == e || w == e then true else mixed x w e != 0))) = true := by
  decide

end RKCert.ReviewedNative.ERK10BalancedFourMarks
#print axioms RKCert.ReviewedNative.ERK10BalancedFourMarks.allMixed
