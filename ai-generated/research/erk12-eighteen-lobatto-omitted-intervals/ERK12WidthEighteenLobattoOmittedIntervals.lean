module
public import ERK12WidthEighteenGaussOmittedIntervals

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals

open GaussIntervals

/-- Exact ordered boxes for 0, the five fixed interior Lobatto
roots, and 1. The midpoint is bracketed strictly as well. -/
def lobattoBox (j : Nat) : I :=
  match j with
  | 0 => point 0
  | 1 => ⟨84888051860,84888051861,D⟩
  | 2 => ⟨265575603264,265575603265,D⟩
  | 3 => ⟨499999999999,500000000001,D⟩
  | 4 => ⟨734424396735,734424396736,D⟩
  | 5 => ⟨915111948139,915111948140,D⟩
  | _ => point 1

def lobattoNumerator (n : Int) : Int :=
  132*n^5-330*n^4*D+300*n^3*D^2-120*n^2*D^3+20*n*D^4-D^5

def primitive60Box (box : Nat→ I) (j : Nat) (S : List Nat) : I :=
  let x := box j
  let pol := S.foldl (fun coeff i=>factor (box i) coeff) [point 1]
  let norm := (List.range pol.length).zipWith
    (fun k a=>mul (point (Int.ofNat (60/(k+2)))) a) pol
  mul (mul x x) (eval x norm)

def reverseIds : List Nat := [1,2,3,4,5,6]
def forwardIds : List Nat := [0,1,2,3,4,5]

def reverseMasks (j : Nat) : List (List Nat) :=
  (rootSubsets (reverseIds.filter (· != j))).filter (fun xs=>xs.length≤ 3)

def forwardMasks (j : Nat) : List (List Nat) :=
  (rootSubsets (forwardIds.filter (· != j))).filter (fun xs=>xs.length=4)

def bracketCheck (i : Nat) : Prop :=
  let z:=lobattoBox i
  0< z.lo ∧ z.lo< z.hi ∧ z.hi< z.den ∧
    lobattoNumerator z.lo * lobattoNumerator z.hi< 0

def reverseCheck (i : Nat) : Prop :=
  (reverseMasks i).length=26 ∧
    ((reverseMasks i).map (fun xs=>strongSign (primitive60Box lobattoBox i xs))).all (· != 0)=true

def forwardCheck (i : Nat) : Prop :=
  (forwardMasks i).length=(if i=6 then 15 else 5) ∧
    ((forwardMasks i).map (fun xs=>strongSign (primitive60Box lobattoBox i xs))).all (· != 0)=true

theorem lobatto_bracket_1 : bracketCheck 1 := by unfold bracketCheck; decide
theorem lobatto_bracket_2 : bracketCheck 2 := by unfold bracketCheck; decide
theorem lobatto_bracket_3 : bracketCheck 3 := by unfold bracketCheck; decide
theorem lobatto_bracket_4 : bracketCheck 4 := by unfold bracketCheck; decide
theorem lobatto_bracket_5 : bracketCheck 5 := by unfold bracketCheck; decide

theorem lobatto_reverse_1 : reverseCheck 1 := by unfold reverseCheck; decide
theorem lobatto_reverse_2 : reverseCheck 2 := by unfold reverseCheck; decide
theorem lobatto_reverse_3 : reverseCheck 3 := by unfold reverseCheck; decide
theorem lobatto_reverse_4 : reverseCheck 4 := by unfold reverseCheck; decide
theorem lobatto_reverse_5 : reverseCheck 5 := by unfold reverseCheck; decide
theorem lobatto_reverse_6 : reverseCheck 6 := by unfold reverseCheck; decide

theorem lobatto_forward_1 : forwardCheck 1 := by unfold forwardCheck; decide
theorem lobatto_forward_2 : forwardCheck 2 := by unfold forwardCheck; decide
theorem lobatto_forward_3 : forwardCheck 3 := by unfold forwardCheck; decide
theorem lobatto_forward_4 : forwardCheck 4 := by unfold forwardCheck; decide
theorem lobatto_forward_5 : forwardCheck 5 := by unfold forwardCheck; decide
theorem lobatto_forward_6 : forwardCheck 6 := by unfold forwardCheck; decide

def positiveCount (j : Nat) (bank : List (List Nat)) : Nat :=
  (bank.filter (fun xs=>strongSign (primitive60Box lobattoBox j xs) == 1)).length

theorem lobatto_reverse_counts :
    reverseIds.map (fun j=>positiveCount j (reverseMasks j))=[11,14,13,12,17,18] := by decide

theorem lobatto_forward_counts :
    reverseIds.map (fun j=>positiveCount j (forwardMasks j))=[1,3,3,1,5,9] := by decide

#print axioms lobatto_bracket_1
#print axioms lobatto_reverse_1
#print axioms lobatto_reverse_2
#print axioms lobatto_reverse_3
#print axioms lobatto_reverse_4
#print axioms lobatto_reverse_5
#print axioms lobatto_reverse_6
#print axioms lobatto_forward_1
#print axioms lobatto_forward_6
#print axioms lobatto_reverse_counts
#print axioms lobatto_forward_counts

end RKResearch.Certified.Graded.ERK12.WidthEighteen.LobattoIntervals
end
