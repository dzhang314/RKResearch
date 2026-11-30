module

public import Init

@[expose] public section

namespace RKCert.ERK10ThreeZeroQuarticUnbalanced

def p : Int := 59
def roots : List Int := [14, 23, 37, 46]

def lobatto (x : Int) : Int :=
  (42*x^4 - 84*x^3 + 56*x^2 - 14*x + 1) % p

-- Coefficients after synthetic division of X * L4 by X-a.
def r3 (a : Int) : Int := (-84 + a*42) % p
def r2 (a : Int) : Int := (56 + a*r3 a) % p
def r1 (a : Int) : Int := (-14 + a*r2 a) % p
def r0 (a : Int) : Int := (1 + a*r1 a) % p

-- Inverses of 2, 3, 4, 5 modulo 59 are 30, 20, 15, 12.
def primitive (a x : Int) : Int :=
  (r0 a*x + 30*r1 a*x^2 + 20*r2 a*x^3 + 15*r3 a*x^4 + 12*42*x^5) % p

theorem completePrimitiveTable :
    ((List.range 59).map Int.ofNat).filter (fun x => lobatto x == 0) =
      [14, 23, 37, 46] ∧
    roots.map (fun a => a*r0 a % p) = [0, 0, 0, 0] ∧
    roots.map (fun a => roots.map (primitive a)) =
      [[24, 6, 41, 8], [42, 51, 29, 50], [6, 28, 18, 8], [38, 40, 19, 56]] ∧
    (roots.flatMap (fun a => roots.map (primitive a))).foldl (fun x y => x*y % p) 1 = 47 := by
  decide

end RKCert.ERK10ThreeZeroQuarticUnbalanced
