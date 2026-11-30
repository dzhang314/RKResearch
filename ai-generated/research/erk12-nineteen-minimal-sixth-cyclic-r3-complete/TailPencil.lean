module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.TailPencil

def p : Int := 71

def red (a : Int) : Int := a % p

def inv (a : Int) : Int := red (a^69)

-- All coefficient lists are ascending.
def j5 : List Int := [-6,105,-560,1260,-1260,462]
def j6 : List Int := [7,-168,1260,-4200,6930,-5544,1716]

def ac : List Int :=
  [13,46,63,56,27,5,30,46,52,14,13,70,45,17,46,40,65,30,0,45,33,11,
   30,20,24,7,60,14,4,26,48,21,7,49,14,9,17,39,30,4,43,53,16,29,53,7,
   8,61,0,33,31,34,63,25,57,41,17,70,66,34,23,24,68,32,26,12]

def bc : List Int :=
  [43,67,15,55,2,55,26,66,23,53,65,15,52,26,45,56,18,23,0,1,0,43,62,
   5,26,70,2,27,18,30,29,11,65,7,21,47,25,22,10,25,47,55,3,66,15,44,
   36,67,47,57,14]

def eval (f : List Int) (x : Int) : Int :=
  f.foldr (fun a b => red (a+x*b)) 0

def lead (f : List Int) : Int := f.getLastD 0

def coeff (f : List Int) (j : Nat) : Int := f[j]?.getD 0

-- Divide J5(x) J6(X) - J6(x) J5(X) synthetically by X - x.
def dAt (x : Int) : List Int :=
  let num := (List.range 7).map (fun j => red (eval j5 x * coeff j6 j - eval j6 x * coeff j5 j))
  num.reverse.dropLast.foldl (fun q a => red (a+x*q.headD 0) :: q) []

def iFactors : List Int := [30,20,15,12,10]
def hFactors : List Int := [60,30,20,15,12]

def iAt (x : Int) (d : List Int) : List Int :=
  (List.range 5).map fun e =>
    red (((List.range (5-e)).map fun j => coeff iFactors j * x^j * coeff d (j+e+1)).sum)

def hAt (d : List Int) : List Int :=
  (List.range 6).map fun e =>
    red (((List.range (5-e)).map fun j => coeff hFactors j * coeff d (j+e+1)).sum
      - coeff d e * (hFactors.take e).sum)

def trim (f : List Int) : List Int := (f.reverse.dropWhile (· == 0)).reverse

def monic (f : List Int) : List Int := f.map fun a => red (a * inv (lead f))

def reduceOnce (f g : List Int) (gInv : Int) : List Int :=
  let z := f.length-g.length
  let r := red (lead f*gInv)
  trim (f.take z ++ List.zipWith (fun a b => red (a-r*b)) (f.drop z) g)

def remAux (g : List Int) (gInv : Int) : Nat → List Int → List Int
  | 0, f => f
  | n+1, f =>
    if g.isEmpty || f.length < g.length then f
    else remAux g gInv n (reduceOnce f g gInv)

def rem (f g : List Int) : List Int :=
  remAux g (inv (lead g)) f.length f

def gcdAux : Nat → List Int → List Int → List Int
  | 0, f, _ => monic f
  | n+1, f, g => if g.isEmpty then monic f else gcdAux n g (rem f g)

def gcd (f g : List Int) : List Int := gcdAux (g.length+1) f g

-- Resultant recurrence holds while f,g have the displayed actual degrees.
def resAux : Nat → List Int → List Int → Int
  | 0, _, _ => 0
  | n+1, f, g =>
    if g.isEmpty then 0
    else if g.length == 1 then red (lead g^(f.length-1))
    else
      let r := rem f g
      if r.isEmpty then 0
      else
        let sg : Int := if (f.length-1)*(g.length-1)%2 == 0 then 1 else -1
        red (sg * lead g^(f.length-r.length) * resAux n g r)

def res (f g : List Int) : Int := resAux (g.length+1) f g

-- When d's lead vanishes, i and h also lose their top coefficients.
-- The fixed-degree Sylvester first column then vanishes (resultants zero).
def check (x : Int) : Bool :=
  let d := dAt x
  let i := iAt x d
  let h := hAt d
  let guard := d.length == 6 && i.length == 5 && h.length == 6 &&
    lead i == red (30 * lead d) && lead h == red (-137 * lead d)
  let v := if lead d == 0 then (0, 0) else (res d i, res d h)
  guard && v == (eval ac x, eval bc x)

def block (j : Nat) : Bool :=
  (List.range 11).all fun k => check (Int.ofNat (11*j+k))

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem grid0 : block 0 = true := by decide
theorem grid1 : block 1 = true := by decide
theorem grid2 : block 2 = true := by decide
theorem grid3 : block 3 = true := by decide
theorem grid4 : block 4 = true := by decide
theorem grid5 : block 5 = true := by decide

theorem resultantsGuard :
    ac.length = 66 ∧ bc.length = 51 ∧ lead ac = 12 ∧ lead bc = 14 := by decide

theorem resultantGcd : gcd ac bc = monic j5 := by decide

theorem jacobiGuards :
    lead j5 % p ≠ 0 ∧ lead j6 % p ≠ 0 ∧ gcd (j6.map red) (j5.map red) = [1] := by decide

theorem actualGrades : 4+1+1 = 6 ∧ 4+(6+1) = 11 ∧ 6+5 = 11 := by decide

end RKCert.Research.ERK12.TailPencil
