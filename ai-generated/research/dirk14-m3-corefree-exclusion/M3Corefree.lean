module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M3Corefree

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def mulLin (p : List Int) (a : Int) : List Int :=
  List.zipWith (·+·) (p.map (-a * ·) ++ [0]) (0::p)
def hull (S : List Int) : List Int := S.foldl mulLin [1]
def val (p : List Int) (a : Int) : Int := p.foldr (fun x y => x+a*y) 0
def Jclear (p : List Int) (a : Int) (k : Nat) : Int :=
  p.zipIdx.foldl (fun s (x,j) => s+x*(840/Int.ofNat (j+k+1))*a^(j+k+1)) 0
def subsets (n : Nat) (xs : List Int) : List (List Int) :=
  match xs with
  | [] => if n == 0 then [[]] else []
  | a::t => if n == 0 then [[]] else
      (subsets (n-1) t).map (a::·) ++ subsets n t
def D : List Int := [1,-27,225,-825,1485,-1287,429]
def H8 : List Int := [0,14,-336,2520,-8400,13860,-11088,3432]
def allCardinals (S : List Int) : List Int :=
  S.flatMap fun a =>
    (S.filter (· != a)).flatMap fun b =>
      (S.filter (fun x => x != a && x != b)).map fun t =>
        let P := hull (0::1::S.filter (· != t))
        Jclear P a 0 * val H8 b - Jclear P b 0 * val H8 a
def allQuartics (S : List Int) : List Int :=
  S.flatMap fun a =>
    (subsets 4 (S.filter (· != a))).map fun P => Jclear (hull P) a 1
def prodMod (m : Int) (xs : List Int) : Int :=
  xs.foldl (fun a x => a*x%m) 1
def split (m : Int) (S : List Int) : Bool :=
  (hull S).map (fun x => 429*x%m) == D.map (fun x => x%m)
def p131 : List Int := [4,12,27,105,120,128]
def p1237 : List Int := [184,435,507,731,803,1054]

theorem check131 :
    split 131 p131 = true ∧ (allCardinals p131).length = 120 ∧
    (allQuartics p131).length = 30 ∧
    prodMod 131 (allCardinals p131) = 75 ∧ prodMod 131 (allQuartics p131) = 14 := by decide

theorem check1237 :
    split 1237 p1237 = true ∧ (allCardinals p1237).length = 120 ∧
    (allQuartics p1237).length = 30 ∧
    prodMod 1237 (allCardinals p1237) = 27 ∧ prodMod 1237 (allQuartics p1237) = 650 := by decide

theorem contactsAndSlots :
    (19-2-8:Nat)=9 ∧ (9-4:Nat)=5 ∧ (12-5:Nat)=7 ∧ (9-2:Nat)=7 := by decide

end RKResearch.DIRK14.M3Corefree

#print axioms RKResearch.DIRK14.M3Corefree.check131
#print axioms RKResearch.DIRK14.M3Corefree.check1237
