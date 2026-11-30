module

public import Init

@[expose] public section

namespace RKResearch.ERK10LobattoEightZeroCardinal

/-- Exact nonterminal cardinal primitive numerators on the split grid. -/
def lobatto (x : Int) : Int := (42*x^4-84*x^3+56*x^2-14*x+1) % 59

def grid : List Int := [14,23,37,46]

theorem full_split : ((List.range 59).map Int.ofNat).filter (fun x => lobatto x == 0) = grid := by
  decide

/-- Synthetic division of X L(X) by X-v, followed by 60 times the primitive. -/
def upperRead (u v : Int) : Int :=
  let q4 : Int := 42
  let q3 := -84+v*q4
  let q2 := 56+v*q3
  let q1 := -14+v*q2
  let q0 := 1+v*q1
  (60*q0*u+30*q1*u^2+20*q2*u^3+15*q3*u^4+12*q4*u^5) % 59

theorem residue_matrix : grid.map (fun u => grid.map (upperRead u)) =
    [[24,42,6,38],[6,51,28,40],[41,29,18,19],[8,50,8,56]] := by decide

open Lean.Grind
theorem squareClear {K : Type} [CommRing K] (p w : K) :
    16*(10*p^2-15*p*w+6*w^2)=6*(4*w-5*p)^2+10*p^2 := by
  grind only

end RKResearch.ERK10LobattoEightZeroCardinal

#print axioms RKResearch.ERK10LobattoEightZeroCardinal.full_split
#print axioms RKResearch.ERK10LobattoEightZeroCardinal.residue_matrix
#print axioms RKResearch.ERK10LobattoEightZeroCardinal.squareClear
