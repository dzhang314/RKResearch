module

public import Init

@[expose] public section

namespace ERK12SoleOriginFixedModel

def L : List Int := [1,-42,420,-1680,3150,-2772,924]
def J5 : List Int := [-6,105,-560,1260,-1260,462,0]
def J6 : List Int := [7,-168,1260,-4200,6930,-5544,1716]
def entry (p : List Int) (k : Nat) : Int := p[k]?.getD 0
def mom (p : List Int) (k : Nat) : Int :=
  (List.range 7).foldl (fun t i =>
    t + entry p i * Int.ofNat (360360 / (i+k+1))) 0

theorem fixed_model :
    entry L 0 = 1 ∧ (L.foldl (fun a b => a+b) 0) = 1 ∧
    ((List.range 6).all (fun k => mom L k == 0)) = true ∧
    ((List.range 5).all (fun k => mom J5 (k+1) == 0)) = true ∧
    ((List.range 6).all (fun k => mom J6 (k+1) == 0)) = true ∧
    L.map (fun t => 13*t) =
      (List.range 7).map (fun k => 6*entry J5 k+7*entry J6 k) := by
  decide

end ERK12SoleOriginFixedModel

