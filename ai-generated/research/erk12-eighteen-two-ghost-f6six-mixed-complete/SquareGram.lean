module

import Init

namespace RKResearch.ERK12MixedGhostHeadMask

-- Ascending coefficients: J₀, 3 J₁, and 10 J₂ for weight X.
private def basis : List (List Int) := [[1], [-2,3], [3,-12,10]]

private def weightedGram60 (p q : List Int) : Int :=
  ((List.range p.length).zip p).foldl
    (fun outer (i,a) =>
      outer + ((List.range q.length).zip q).foldl
        (fun inner (j,b) => inner + a*b*Int.ofNat (60 / (i+j+2))) 0)
    0

example : basis.map (fun p => basis.map (weightedGram60 p)) =
    [[30,0,0],[0,15,0],[0,0,10]] := by decide

end RKResearch.ERK12MixedGhostHeadMask
