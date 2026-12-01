module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedMaximalBadClockTiming

def coeff (a : List Int) (i : Nat) : Int := a[i]?.getD 0

def mul (a b : List Int) : List Int :=
  (List.range 5).map (fun k =>
    ((List.range (k+1)).map (fun i => coeff a i * coeff b (k-i))).sum)

def a : List Int := [6]
def b : List Int := [0,4]
def c : List Int := [0,0,3]
def d : List Int := [20,-30]
def e : List Int := [15,-20]
def f : List Int := [12,-15]
def g : List Int := [10,-12]
def D : List Int := [36,-200,435,-420,150]

def determinant : List Int :=
  let u := mul a (mul e g)
  let v := mul b (mul f e)
  let w := mul c (mul d f)
  let x := mul c (mul e e)
  let y := mul b (mul d g)
  let z := mul a (mul f f)
  (List.range 5).map (fun k => coeff u k + coeff v k + coeff w k -
    coeff x k - coeff y k - coeff z k)

theorem determinantIdentity : determinant = D := by decide

theorem positiveSquareIdentity :
    (D.map (fun k => 192*k)) =
    ((List.range 5).map (fun i =>
      8 * coeff (mul [25,-84,60] [25,-84,60]) i +
      3 * coeff (mul [-25,32] [-25,32]) i +
      if i = 0 then 37 else 0)) := by decide

theorem gradeCaps : 2+3+1=6 ∧ 2+2+1+1=6 ∧ 2+1+1=4 := by decide

theorem bothBad (b : Nat) (hb : b ≤ 2) (hz : b ≠ 0) (ho : b ≠ 1) :
    b = 2 := by omega

end RKResearch.ERK12.AlignedMaximalBadClockTiming
