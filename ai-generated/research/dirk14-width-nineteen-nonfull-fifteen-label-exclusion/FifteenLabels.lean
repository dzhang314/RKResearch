module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.FifteenLabels

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def mulLin (p : List Int) (a : Int) : List Int :=
  List.zipWith (·+·) (p.map (-a * ·) ++ [0]) (0::p)
def hull (S : List Int) : List Int := S.foldl mulLin [1]
def Jclear (p : List Int) (a : Int) : Int :=
  p.zipIdx.foldl (fun s (x,k) => s+x*(420/Int.ofNat (k+1))*a^(k+1)) 0
def subsets (n : Nat) (xs : List Int) : List (List Int) :=
  match xs with
  | [] => if n == 0 then [[]] else []
  | a::t => if n == 0 then [[]] else
      (subsets (n-1) t).map (a::·) ++ subsets n t
def factors (p : Int) (S q : List Int) (lc : Int) : Bool :=
  (hull S).map (fun x => lc*x%p) == q.map (fun x => x%p)
def gp (S : List Int) : List Int :=
  S.flatMap fun a => (subsets 4 (S.filter (· != a))).map fun T => Jclear (hull T) a
def rp (S : List Int) : List Int :=
  S.flatMap fun a =>
    (S.filter (· != 0)).map fun z => Jclear (hull (S.filter (· != a))) z
def productMod (p : Int) (xs : List Int) : Int :=
  xs.foldl (fun s x => s*x%p) 1
def L7 : List Int := [-1,56,-756,4200,-11550,16632,-12012,3432]
def Radau : List Int := [0,7,-168,1260,-4200,6930,-5544,1716]
def nodes643 : List Int := [69,101,265,322,379,543,575]
def nodes673 : List Int := [122,129,309,337,365,545,552]
def nodes40849 : List Int := [0,30310,20819,9891,8685,8419,435]

theorem gauss643 :
    factors 643 nodes643 L7 3432 = true ∧
    (gp nodes643).length = 105 ∧ productMod 643 (gp nodes643) = 246 := by decide
theorem gauss673 :
    factors 673 nodes673 L7 3432 = true ∧
    (gp nodes673).length = 105 ∧ productMod 673 (gp nodes673) = 516 := by decide
theorem radau40849 :
    factors 40849 nodes40849 Radau 1716 = true ∧
    (rp nodes40849).length = 42 ∧ productMod 40849 (rp nodes40849) = 35718 := by decide
theorem gradeBudgets :
    (3+4+6:Nat)=13 ∧ (3+2+6:Nat)=11 ∧ (2+5+6:Nat)=13 ∧
    (2+1+2+6:Nat)=11 ∧ (19-15-1:Nat)=3 ∧ (19-13-2:Nat)=4 := by decide

end RKResearch.DIRK14.FifteenLabels

#print axioms RKResearch.DIRK14.FifteenLabels.gauss643
#print axioms RKResearch.DIRK14.FifteenLabels.radau40849
