module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M6LowCore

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

def contacts (S : List Int) (n : Nat) (affine : Bool) : List Int :=
  S.flatMap fun a =>
    (subsets n (0::S.filter (· != a))).map fun roots =>
      let f := hull roots
      let j := Jclear f a 1
      if affine then j * Jclear f a 3 - (Jclear f a 2)^2 else j

def sizes (S : List Int) : List Nat :=
  [(contacts S 2 false).length,(contacts S 3 false).length,
   (contacts S 4 false).length,(contacts S 2 true).length,
   (contacts S 3 true).length]

def products (p : Int) (S : List Int) : List Int :=
  let g n affine := (contacts S n affine).foldl (fun a x => a*x%p) 1
  [g 2 false,g 3 false,g 4 false,g 2 true,g 3 true]

def p1237 : List Int := [184,435,507,731,803,1054]
def p202751 : List Int := [8122,39185,86172,116580,163567,194630]

theorem fixed1237 :
    split 1237 p1237 = true ∧ sizes p1237 = [90,120,90,90,120] ∧
    products 1237 p1237 = [1185,819,1095,876,739] := by decide

theorem fixed202751 :
    split 202751 p202751 = true ∧ sizes p202751 = [90,120,90,90,120] ∧
    products 202751 p202751 = [13650,31435,86910,114867,104339] := by decide

open Lean.Grind
variable {K : Type} [CommRing K]

theorem affineCancellation (j₁ j₂ j₃ r : K)
    (h₂ : j₂ = r*j₁) (h₃ : j₃ = r*j₂) :
    j₁*j₃ - j₂^2 = 0 := by grind only

theorem localSquareCoupling (a r h u : K) (H : 1 = a*h+r*u) :
    r*(h*u) = h-a*h^2 := by
  have Q := congrArg (fun x => x*h) H
  grind only

theorem paidGrades : (4+1+2:Nat)=7 ∧ (4+2+1:Nat)=7 ∧ (3+6:Nat)=9 := by decide

end RKResearch.DIRK14.M6LowCore

#print axioms RKResearch.DIRK14.M6LowCore.fixed1237
#print axioms RKResearch.DIRK14.M6LowCore.fixed202751
#print axioms RKResearch.DIRK14.M6LowCore.localSquareCoupling
