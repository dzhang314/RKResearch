module

public import Init

@[expose] public section
namespace RKResearch.ERK12MinimumBackwardTwoGhosts

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem twoAmplitudes {R : Type u} [Grind.CommRing R] (a b x y : R)
    (split : ∀ r s : R, r*s=0 → r=0 ∨ s=0)
    (ha : a≠0) (hx : x≠0)
    (m1 : a*x+b*y=0) (m2 : a*x^2+b*y^2=0) : x=y := by
  have m : (a*x)*(x-y)=0 := by
    calc
      _ = (a*x^2+b*y^2)-(a*x+b*y)*y := by grind only
      _ = 0 := by rw [m1,m2]; grind only
  have ax : a*x≠0 := fun h => (split _ _ h).elim ha hx
  have hxy : x-y=0 := (split _ _ m).resolve_left ax
  grind only

def d (x : Int) : Int := 132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def roots181 : List Int := [52,81,91,101,130]
def roots43 : List Int := [2,9,22,35,42]

def inv (p : Nat) (n : Nat) : Int :=
  match p,n with
  | 181, 1 => 1 | 181, 2 => 91 | 181, 3 => 121 | 181, 4 => 136
  | 181, 5 => 145 | 181, 6 => 151 | 181, 7 => 26
  | 43, 1 => 1 | 43, 2 => 22 | 43, 3 => 29 | 43, 4 => 11
  | 43, 5 => 26 | 43, 6 => 36 | 43, 7 => 37
  | _,_ => 0

def subsets : List Int → List (List Int)
  | [] => [[]]
  | a::xs => let t := subsets xs; t ++ t.map (a::·)

def timesRoot (a : Int) : List Int → List Int
  | [] => []
  | x::xs => ((-a)*x)::go x xs
where
  go (prev : Int) : List Int → List Int
    | [] => [prev]
    | x::xs => (prev-a*x)::go x xs

def poly (seeds : List Int) (zs : List Int) : List Int :=
  zs.foldl (fun as z => timesRoot z as) seeds

def integral (p : Nat) (as : List Int) (x : Int) : Int :=
  (((List.range as.length).zip as).foldl
    (fun s (n,a) => s + a*x^(n+1)*inv p (n+1)) 0) % Int.ofNat p

def gates (p : Nat) (xs : List Int) (seeds : List Int)
    (accept : Nat → Bool) : List Int :=
  ((subsets xs).filter fun s => accept s.length).flatMap fun s =>
    (xs.filter fun x => !(s.contains x)).map fun x => integral p (poly seeds s) x

def plain181 : List Int := gates 181 roots181 [0,1] (fun n => decide (n≤4))
def masked181 : List Int := gates 181 roots181 [0,1,-1] (fun n => decide (n≤2))
def masked43 : List Int := gates 43 roots43 [0,1,-1] (fun n => n==3)

theorem splitRoots :
    roots181.Nodup ∧ roots43.Nodup ∧
    (roots181.map (fun x => d x % 181)) = [0,0,0,0,0] ∧
    (roots43.map (fun x => d x % 43)) = [0,0,0,0,0] ∧
    (132:Int)%181 ≠ 0 ∧ (132:Int)%43 ≠ 0 := by decide

theorem denominatorGuards :
    (List.range 7).all (fun i => (Int.ofNat (i+1)*inv 181 (i+1))%181==1) = true ∧
    (List.range 7).all (fun i => (Int.ofNat (i+1)*inv 43 (i+1))%43==1) = true := by decide

theorem plainGate :
    plain181.length=80 ∧ plain181.all (· != 0)=true ∧
    plain181.foldl (fun p q => (p*q)%181) 1=54 := by decide

theorem maskGates :
    masked181.length=55 ∧ masked43.length=20 ∧
    masked181.all (· != 0)=true ∧ masked43.all (· != 0)=true ∧
    masked181.foldl (fun p q => (p*q)%181) 1=177 ∧
    masked43.foldl (fun p q => (p*q)%43) 1=32 := by decide

end RKResearch.ERK12MinimumBackwardTwoGhosts

#print axioms RKResearch.ERK12MinimumBackwardTwoGhosts.twoAmplitudes
#print axioms RKResearch.ERK12MinimumBackwardTwoGhosts.plainGate
#print axioms RKResearch.ERK12MinimumBackwardTwoGhosts.maskGates

