module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.ConstantReflectionQuintic

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def mulLin (p : List Int) (a : Int) : List Int :=
  List.zipWith (·+·) (p.map (-a * ·) ++ [0]) (0::p)
def hull (S : List Int) : List Int := S.foldl mulLin [1]
def Jclear (p : List Int) (a : Int) (k : Nat) : Int :=
  p.zipIdx.foldl (fun s (x,j) => s+x*(840/Int.ofNat (j+k+1))*a^(j+k+1)) 0
def subsets (n : Nat) (xs : List Int) : List (List Int) :=
  match xs with
  | [] => if n == 0 then [[]] else []
  | a::t => if n == 0 then [[]] else
      (subsets (n-1) t).map (a::·) ++ subsets n t

def D : List Int := [1,-27,225,-825,1485,-1287,429]
def split (p : Int) (S : List Int) : Bool :=
  (hull S).map (fun x => 429*x%p) == D.map (fun x => x%p)

def contacts (S : List Int) (affine : Bool) : List Int :=
  S.flatMap fun a =>
    (subsets (if affine then 3 else 4) (S.filter (· != a))).map fun roots =>
      let f := hull (0::roots)
      let j := Jclear f a 0
      if affine then j * Jclear f a 2 - (Jclear f a 1)^2 else j

def products (p : Int) (S : List Int) : List Int :=
  [false,true].map fun affine => (contacts S affine).foldl (fun a x => a*x%p) 1

def p1237 : List Int := [184,435,507,731,803,1054]
def p202751 : List Int := [8122,39185,86172,116580,163567,194630]

theorem checked1237 :
    split 1237 p1237 = true ∧ (contacts p1237 false).length = 30 ∧
    (contacts p1237 true).length = 60 ∧
    products 1237 p1237 = [650,915] := by decide
theorem checked202751 :
    split 202751 p202751 = true ∧ (contacts p202751 false).length = 30 ∧
    (contacts p202751 true).length = 60 ∧
    products 202751 p202751 = [81736,72054] := by decide

end RKResearch.DIRK14.ConstantReflectionQuintic

#print axioms RKResearch.DIRK14.ConstantReflectionQuintic.checked1237
#print axioms RKResearch.DIRK14.ConstantReflectionQuintic.checked202751
