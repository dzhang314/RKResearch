module
public import Init

@[expose] public section
namespace RKResearch.ERK12CardinalPairs

def prime : Int := 181
def labels : List Int := [167, 13, 66, 119, 146]

def scaledLobatto (x : Int) : Int :=
  x^5 - 330*x^4 + 300*132*x^3 - 120*132^2*x^2 + 20*132^3*x - 132^4

/-- Descending synthetic division by X-s of the monic scaled D. -/
def q3 (s : Int) := s-330
def q2 (s : Int) := s*q3 s+300*132
def q1 (s : Int) := s*q2 s-120*132^2
def q0 (s : Int) := s*q1 s+20*132^3

/-- 420 times the primitive of X multiplied by the quotient.
The input label is the excluded root s, not the target t. -/
def cleared (s t : Int) : Int :=
  210*q0 s*t^2+140*q1 s*t^3+105*q2 s*t^4+84*q3 s*t^5+70*t^6

def residueTable : List (List Int) :=
  labels.map (fun g=>labels.map (fun x=>cleared g x % prime))

theorem roots_and_all_ordered_primitive_residues :
    labels.map (fun x=>scaledLobatto x % prime) = [0,0,0,0,0] ∧
    residueTable = [[32,135,106,34,59],[4,180,117,130,144],[175,123,119,114,100],
      [26,3,141,144,138],[103,99,147,118,80]] ∧
    residueTable.all (fun r=>r.all (fun x=>decide (x ≠ 0))) = true := by decide

end RKResearch.ERK12CardinalPairs

#print axioms RKResearch.ERK12CardinalPairs.roots_and_all_ordered_primitive_residues
end
