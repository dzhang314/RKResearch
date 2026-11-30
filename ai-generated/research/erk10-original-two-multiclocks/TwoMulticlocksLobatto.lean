module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.ERK10TwoMulticlocksLobatto

def p : Nat := 227
def sub (a b : Nat) : Nat := (a%p+p-b%p)%p
def roots : List Nat := [24,51,177,204]
def old : List Nat := 0 :: roots
def lob (x : Nat) : Nat := sub (42*x^4+56*x^2+1) (84*x^3+14*x)
def y (x : Nat) : Nat := sub 1 x
def triple (a b q : Nat) : Nat :=
  sub (3*(y q)^2+6*y a*y b) (4*(y a+y b)*y q)

theorem split : roots.all (fun x => lob x == 0) = true := by decide
theorem doubling : old.all (fun a => old.all (fun b =>
    if a==b then true else sub (2*a) (1+b) != 0)) = true := by decide
theorem thirdMasked : old.all (fun a => old.all (fun b => old.all (fun q =>
    if a==b || a==q || b==q then true else triple a b q != 0))) = true := by decide

end RKCert.ReviewedNative.ERK10TwoMulticlocksLobatto
#print axioms RKCert.ReviewedNative.ERK10TwoMulticlocksLobatto.thirdMasked
