module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.ThreePhaseNormalize

def identities (a b c : Int) : Bool :=
  let d := (a-b)*(a-c)*(b-c)
  let u := b*c*(b-c)
  let v := -a*c*(a-c)
  let w := a*b*(a-b)
  (u+v+w == d) && (u*a+v*b+w*c == 0) &&
    (u*a*a+v*b*b+w*c*c == 0)

def exactGrid : Bool :=
  (List.range 3).all (fun a =>
    (List.range 3).all (fun b =>
      (List.range 3).all (fun c => identities a b c)))

theorem phaseGrid : exactGrid = true := by decide

theorem atMostTwoHigh {a b c d : Nat}
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : 4 ≤ c) (budget : a+b+c ≤ d) :
    ¬ d ≤ 11 := by omega

theorem twoHighAffine {a b : Nat}
    (ha : 4 ≤ a) (hb : 4 ≤ b) (budget : a+b ≤ 11) :
    a ≤ 7 ∧ b ≤ 7 := by omega

end RKCert.Research.ERK12.ThreePhaseNormalize
