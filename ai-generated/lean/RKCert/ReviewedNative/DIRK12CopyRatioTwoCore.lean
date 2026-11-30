module

public import Init

/-! Portable arithmetic used in the exact two-copy ratio-2 obstruction.
The scalar support and mixed tests are proved separately. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12CopyRatioTwoCore

def fac : Int := 479001600
def lobatto : List Int := [-1,20,-120,300,-330,132]
def alpha : List Int := [37376,-1512000,15469440,-50899200,51870720]
def beta : List Int := [-38293,727800,-2701920,3616800,-1620960]

def moment (j : Nat) : Int := fac / ((j+2 : Int) * (j+3 : Int))

def det : Nat → List (List Int) → Int
  | 0, _ => 1
  | n+1, M =>
    (M.headD []).zipIdx.foldl (fun acc (a,j) =>
      acc + (-1)^j * a * det n (M.tail.map (fun r => r.take j ++ r.drop (j+1)))) 0

def hb : List (List Int) :=
  (List.range 5).map (fun i => (List.range 5).map (fun j => moment (i+j)))

def read (j : Nat) : Int :=
  lobatto.zipIdx.foldl (fun acc (a,i) => acc + a*moment (i+j)) 0

theorem lobatto_hankel : det 5 hb * 31052236723200000 = fac^5 := by decide
theorem determinant_factors :
    (31052236723200000 : Int)=2^13*3^8*5^5*7^5*11 := by decide
theorem lobatto_orthogonal :
    [read 0,read 1,read 2,read 3,read 4] = [0,0,0,0,0] := by decide
theorem endpoints : lobatto.head? = some (-1) ∧ lobatto.sum=1 := by decide

def mulCoeff (f g : List Int) (i : Nat) : Int :=
  (List.range (i+1)).foldl (fun r j => r + f.getD j 0 * g.getD (i-j) 0) 0
def doubled : List Int := lobatto.zipIdx.map (fun (a,i) => a*2^i)
def combination : List Int :=
  (List.range 10).map (fun i => mulCoeff alpha lobatto i + mulCoeff beta doubled i)

theorem ratio_two_bezout : combination = [917,0,0,0,0,0,0,0,0,0] := by decide
theorem ratio_two_integer_factors : (917 : Nat)=7*131 := by decide

def powerMod (p : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 1
  | n+1,a,e =>
    let r:=powerMod p n (a*a%p) (e/2)
    if e%2=1 then a*r%p else r

theorem subgroup_generator_tests :
    ([57648,2,3,5,7,11,131].map (fun i => powerMod 57649 16 i 14412))
      = [1,1,1,1,1,1,1] := by decide
theorem prime_trial_checks :
    ((List.range 240).all (fun i => 57649 % (i+2) != 0)) = true := by decide
theorem prime_trial_range : (240 : Nat)^2 < 57649 ∧ 57649 < 241^2 := by decide

end RKResearch.Certified.DIRK12CopyRatioTwoCore
