module

public import Init

@[expose] public section

namespace ERK12WeightedFibre
def D : List Int := [-1,20,-120,300,-330,132]
def DL : List Int := [-42,840,-5040,12600,-13860,5544]
def entry (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0
-- 27720 is a common multiple of the integration indices 1,...,12.
def integrate (k : Nat) : Int :=
  (List.range 6).foldl (fun s i =>
    (List.range 6).foldl (fun t j =>
      t + entry D i * entry D j * Int.ofNat (27720 / (i+j+k+1))) s) 0
def unary : Int :=
  (List.range 6).foldl (fun s i => s + entry D i * Int.ofNat (27720/(i+1))) 0
theorem checked :
    D.map (fun a => 42 * a) = DL ∧
    unary = 0 ∧ integrate 0 = 1320 ∧ integrate 1 = 660 ∧
    D.foldl (fun s a => s+a) 0 = 1 := by decide
#print axioms checked
end ERK12WeightedFibre
