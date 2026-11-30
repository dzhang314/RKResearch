module

public import Init

@[expose] public section
namespace RKResearch.ERK12MinimumTerminalPair

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def powAux (p : Int) : Nat → Nat → Int → Int → Int
  | 0, _, _, y => y
  | fuel+1, n, x, y =>
    if n == 0 then y
    else powAux p fuel (n/2) (x*x%p) (if n%2 == 1 then y*x%p else y)

def powM (p x : Int) (n : Nat) : Int := powAux p 16 n (x%p) 1

def get (xs : List Int) (j : Nat) : Int := xs[j]?.getD 0

def linearMul (p a : Int) (xs : List Int) : List Int :=
  (List.range (xs.length+1)).map (fun j =>
    ((if j == 0 then 0 else get xs (j-1)) - a*get xs j) % p)

def roots : List Int := [412,790,1234,1300,1419]

def J5int (x : Int) : Int :=
  (-6+x*(105+x*(-560+x*(1260+x*(-1260+x*462)))))%2267

def fixedGates : List Int :=
  roots.flatMap fun a =>
    (roots.filter (· != a)).map fun b =>
      let fs := (roots.filter (fun r => r != a && r != b)).foldl
         (fun acc r => linearMul 2267 r acc) [1]
      (fs.zipIdx).foldl (fun acc (v,j) =>
         (acc + v*powM 2267 a (j+2)*powM 2267 (Int.ofNat (j+2)) 2265)%2267) 0

theorem fixedAll :
    roots.Nodup ∧ roots.map J5int=[0,0,0,0,0] ∧
    roots.all (· != 0)=true ∧ (462 : Int)%2267 ≠ 0 ∧
    fixedGates.length=20 ∧ fixedGates.all (· != 0)=true ∧
    fixedGates.foldl (fun a b => a*b%2267) 1=809 := by decide

def trim (xs : List Int) : List Int :=
  (xs.reverse.dropWhile (· == 0)).reverse

def rem101 : Nat → List Int → List Int → List Int
  | 0, a, _ => a
  | fuel+1, a, b =>
    if a.length < b.length || b.isEmpty then a
    else
      let d := a.length-b.length
      let k := a.getLastD 0 * powM 101 (b.getLastD 0) 99 % 101
      rem101 fuel (trim ((List.range a.length).map fun j =>
        (get a j - if j < d then 0 else k*get b (j-d)) % 101)) b

def gcd101 : Nat → List Int → List Int → List Int
  | 0, a, _ => a
  | fuel+1, a, b => if b.isEmpty then a else gcd101 fuel b (rem101 70 a b)

def quotA : List Int := [93, 49, 0, 54, 71, 85, 15, 48, 81, 46, 87, 3, 37, 80, 89, 82, 52, 19, 95, 72, 16, 84, 64, 17, 78, 44, 31, 29, 9, 47, 63, 33, 48, 100, 24, 57, 4, 98, 11, 77, 1]
def quotB : List Int := [17, 61, 86, 92, 79, 90, 79, 12, 88, 0, 26, 99, 69, 95, 37, 98, 39, 21, 26, 5, 65, 41, 63, 34, 97, 47, 2, 7, 14, 81, 60, 17, 51, 66, 28, 27, 16, 24, 96, 67, 73, 9, 0, 21, 21, 37, 81, 46, 51, 53, 55, 59, 67, 83, 87, 38, 51, 31, 44, 68, 85, 35, 40, 92, 58, 1]

theorem modularCofactors :
    quotA.length=41 ∧ quotB.length=66 ∧ quotA.getLastD 0=1 ∧ quotB.getLastD 0=1 ∧
    (gcd101 70 quotB quotA).length=1 := by decide

end RKResearch.ERK12MinimumTerminalPair

#print axioms RKResearch.ERK12MinimumTerminalPair.fixedAll
#print axioms RKResearch.ERK12MinimumTerminalPair.modularCofactors
