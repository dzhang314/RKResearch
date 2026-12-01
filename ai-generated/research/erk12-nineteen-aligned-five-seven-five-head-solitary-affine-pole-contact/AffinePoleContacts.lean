module
public import Init

@[expose] public section

namespace ERK12.FiveHeadAffinePoleContacts

def d (x : Int) : Int :=
  132*x^5 - 330*x^4 + 300*x^3 - 120*x^2 + 20*x - 1

def rawContact (x : Int) : Int :=
  x^2*(1914*x^4 - 4235*x^3 + 3250*x^2 - 1000*x + 100)

def terminalContact (x : Int) : Int :=
  x^2*(792*x^5 - 2310*x^4 + 2520*x^3 - 1260*x^2 + 280*x - 21)

def splitRoots : List Int := [64, 163, 240, 317, 416]

theorem allRootResidues : splitRoots.map (fun x => d x % 479) = [0,0,0,0,0] := by
  decide

theorem allContactResidues : splitRoots.map
    (fun x => (rawContact x % 479, terminalContact x % 479)) =
      [(184,135), (277,111), (330,404), (333,66), (238,159)] := by decide

theorem clearedProduct :
    (184 * 135 * 277 * 111 * 330 * 404 * 333 * 66 * 238 * 159 : Int) % 479 = 287 := by
  decide

theorem allTrueCosts :
    4 + 1 + 1 = 6 ∧ 5 + 6 = 11 ∧ 3 + 3 + 5 = 11 ∧ 2 + 7 = 9 ∧
      14 + 4 = 1 + 4 + 13 := by decide

theorem exactCut (i early : Nat) (hi : i = early + 4)
    (hl : 4 ≤ early) (hu : early ≤ 9) : 8 ≤ i ∧ i ≤ 13 := by omega

end ERK12.FiveHeadAffinePoleContacts
