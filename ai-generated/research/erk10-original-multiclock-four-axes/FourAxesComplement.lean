module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.ERK10FourAxesComplement
def p : Nat := 227
def sub (a b : Nat) : Nat := (a%p+p-b%p)%p
def inv (a : Nat) : Nat := a^225%p
def roots : List Nat := [24,51,177,204]
def lob (x : Nat) : Nat := sub (42*x^4+56*x^2+1) (84*x^3+14*x)

def mul (a b : List Nat) : List Nat :=
  (List.range (a.length+b.length-1)).map (fun n =>
    ((List.range (n+1)).foldl (fun z i =>
      z+a[i]?.getD 0*b[n-i]?.getD 0) 0)%p)

def hull (xs : List Nat) : List Nat :=
  xs.foldl (fun a x => mul a [sub 0 x,1]) [1]

def J (a : List Nat) : List Nat := 0 :: (List.range a.length).map (fun i =>
  a[i]?.getD 0 * inv (i+1)%p)

def val (a : List Nat) (x : Nat) : Nat :=
  (a.foldr (fun t z => (t+x*z)%p) 0)%p

def gate (u v q : Nat) : Nat :=
  let f := hull [0,u,v]
  let jf := J f
  let jxf := J (0::f)
  let uq := hull [1,1,q,q]
  let ip := val (J (mul jf uq)) 1
  let ix := val (J (mul jxf uq)) 1
  let js := fun x => sub (ix*val jf x) (ip*val jxf x)
  let ju := J (hull [0,0,u,u])
  sub (val ju v * js u) (val ju u * js v)

theorem split : roots.all (fun x => lob x == 0) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allMixed :
    roots.all (fun u => roots.all (fun v => roots.all (fun q =>
      if u==v || u==q || v==q then true else gate u v q != 0))) = true := by
  decide
end RKCert.ReviewedNative.ERK10FourAxesComplement
#print axioms RKCert.ReviewedNative.ERK10FourAxesComplement.allMixed
