module

public import Init

@[expose] public section
namespace RKResearch.ERK12InvariantFinish

open Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem clearedCubicDetector {R : Type u} [Grind.CommRing R] (x y : R) :
    (-x^3)*(3*y^4-4*x*y^3) - (-x^4)*(2*y^3-3*x*y^2) =
      -3*x^3*y^2*(y-x)^2 := by grind only

def roots : List Int := [52,81,91,101,130]
def D (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def inv (n : Nat) : Int :=
  match n with
  | 2 => 91
  | 3 => 121
  | 4 => 136
  | 5 => 145
  | 6 => 151
  | _ => 0

def primitive (a b x : Int) (j : Nat) : Int :=
  x^(j+4)*inv (j+4)-(a+b)*x^(j+3)*inv (j+3)+a*b*x^(j+2)*inv (j+2)

def read (a b x : Int) (j : Nat) : Int :=
  x^(j+1)*(x-a)*(x-b)

def det (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def gate (u v a b : Int) : Int :=
  det (primitive a b u 0) (read a b u 0) (primitive a b v 0)
      (primitive a b u 1) (read a b u 1) (primitive a b v 1)
      (primitive a b u 2) (read a b u 2) (primitive a b v 2)

def assignments : List (Int × Int × Int × Int) :=
  roots.flatMap fun u =>
    roots.flatMap fun v =>
      if u == v then [] else
        (roots.filter fun a => a != u && a != v).flatMap fun a =>
          (roots.filter fun b => b != u && b != v && decide (a<b)).map fun b =>
            (u,v,a,b)

def residues : List Int :=
  assignments.map fun (u,v,a,b) => gate u v a b % 181

theorem splitReceipt :
    roots.Nodup ∧ (roots.map (fun r => D r % 181)) = [0,0,0,0,0] ∧
    (132 : Int) % 181 ≠ 0 ∧
    (List.range 5).all (fun j => (Int.ofNat (j+2)*inv (j+2))%181 == 1) = true := by
  decide

theorem allLobattoCuts :
    residues.length = 60 ∧ residues.all (fun r => r != 0) = true ∧
      residues.foldl (fun p r => (p*r)%181) 1 = 105 := by
  decide

end RKResearch.ERK12InvariantFinish

#print axioms RKResearch.ERK12InvariantFinish.clearedCubicDetector
#print axioms RKResearch.ERK12InvariantFinish.allLobattoCuts

