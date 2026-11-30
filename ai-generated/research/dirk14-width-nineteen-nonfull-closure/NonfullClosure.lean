module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.NonfullClosure

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def mulLin (p : List Int) (a : Int) : List Int :=
  List.zipWith (·+·) (p.map (-a * ·) ++ [0]) (0::p)
def hull (S : List Int) : List Int := S.foldl mulLin [1]
def Jclear (p : List Int) (a : Int) (k : Nat) : Int :=
  p.zipIdx.foldl (fun s (x,j) => s+x*(420/Int.ofNat (j+k+1))*a^(j+k+1)) 0
def subsets (n : Nat) (xs : List Int) : List (List Int) :=
  match xs with
  | [] => if n == 0 then [[]] else []
  | a::t => if n == 0 then [[]] else
      (subsets (n-1) t).map (a::·) ++ subsets n t
def factors (p : Int) (S q : List Int) (lc : Int) : Bool :=
  (hull S).map (fun x => lc*x%p) == q.map (fun x => x%p)
def radauCuts (p : Int) (S : List Int) : List Int :=
  let T := S.map fun x => (1-x)%p
  T.flatMap fun a => (subsets 3 (T.filter (· != a))).map fun B =>
      Jclear (hull B) a 0
def lobattoCuts (S : List Int) (k : Nat) : List Int :=
  S.flatMap fun a =>
    (subsets 4 ((1::S).filter (· != a))).map fun T => Jclear (hull T) a k
def productMod (p : Int) (xs : List Int) : Int :=
  xs.foldl (fun s x => s*x%p) 1

def Radau : List Int := [0,7,-168,1260,-4200,6930,-5544,1716]
def D : List Int := [1,-27,225,-825,1485,-1287,429]
def r40849 : List Int := [0,30310,20819,9891,8685,8419,435]
def l131 : List Int := [4,12,27,105,120,128]
def l1237 : List Int := [184,435,507,731,803,1054]

theorem radau40849 :
    factors 40849 r40849 Radau 1716 = true ∧
    (radauCuts 40849 r40849).length = 140 ∧
    productMod 40849 (radauCuts 40849 r40849) = 16074 := by decide

theorem lobatto131 :
    factors 131 l131 D 429 = true ∧
    (lobattoCuts l131 1).length = 90 ∧
    productMod 131 (lobattoCuts l131 1) = 92 ∧
    productMod 131 (lobattoCuts l131 2) = 69 := by decide

theorem lobatto1237 :
    factors 1237 l1237 D 429 = true ∧
    (lobattoCuts l1237 1).length = 90 ∧
    productMod 1237 (lobattoCuts l1237 1) = 827 ∧
    productMod 1237 (lobattoCuts l1237 2) = 155 := by decide

theorem roleAndDegreeBudgets :
    (13+4+2:Nat)=19 ∧ (14+4+1:Nat)=19 ∧
    (7-4:Nat)=3 ∧ (8-4:Nat)=4 ∧ (5-4:Nat)=1 := by decide

end RKResearch.DIRK14.NonfullClosure

#print axioms RKResearch.DIRK14.NonfullClosure.radau40849
#print axioms RKResearch.DIRK14.NonfullClosure.lobatto131
