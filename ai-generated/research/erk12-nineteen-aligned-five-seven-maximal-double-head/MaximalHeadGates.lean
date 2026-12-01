module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedMaximalDoubleHead
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def roots : List Int := [52,81,91,101,130]
def fRoots : List Int := 0 :: roots
def coefficients : List Int := [-1,20,-120,300,-330,132]

def scaledI (a : List Int) (x : Int) (j : Nat) : Int :=
  (((List.range a.length).map (fun i =>
    (a[i]?.getD 0) * x^(i+j+1) * (60 / Int.ofNat (i+j+1)))).sum) % 181

def quad (r d : Int) : List Int := [r*d, -(r+d), 1]

def gate0 : List Int :=
  roots.flatMap (fun x =>
    fRoots.map (fun t => (10*t*t - 12*x*t + 3*x*x) % 181))

def gate1 : List Int :=
  (roots ++ [1]).flatMap (fun x =>
    [scaledI [1] x 1] ++
    ((fRoots.filter (fun r => r != x)).map (fun r => scaledI [-r,1] x 1)) ++
    (fRoots.flatMap (fun r =>
      ((fRoots.filter (fun d => r < d && r != x && d != x)).map
        (fun d => scaledI (quad r d) x 1)))))

def gate2 : List Int :=
  roots.flatMap (fun x => roots.flatMap (fun r =>
    ((fRoots.filter (fun d => d != r)).map (fun d =>
      let G := quad r d
      let a := scaledI G x 1
      let b := scaledI G x 2
      let c := scaledI G x 3
      (a*c-b*b) % 181))))

def modProduct (a : List Int) : Int :=
  a.foldl (fun x y => (x*y) % 181) 1

theorem fixedArithmetic :
    gate0.length = 30 ∧ modProduct gate0 = 76 ∧
    gate1.length = 102 ∧ modProduct gate1 = 52 ∧
    gate2.length = 125 ∧ modProduct gate2 = 71 := by decide

theorem splitGuards :
    (List.range 181).filter (fun x =>
      ((List.range 6).map (fun i =>
        (coefficients[i]?.getD 0) * (Int.ofNat x)^i)).sum % 181 = 0)
    = [52,81,91,101,130] ∧
    (132:Int) % 181 ≠ 0 ∧ (60:Int) % 181 ≠ 0 := by decide

theorem actualWordCaps :
    2+4=6 ∧ 2+2=4 ∧ 2+2+1+1=6 ∧ 5+1=6 := by decide

theorem rawWidthAccounting (z epsilon : Nat)
    (hz : z ≤ 12) (he : z = 5+7+epsilon) :
    z = 12 ∧ epsilon = 0 := by omega

end RKResearch.ERK12.AlignedMaximalDoubleHead
