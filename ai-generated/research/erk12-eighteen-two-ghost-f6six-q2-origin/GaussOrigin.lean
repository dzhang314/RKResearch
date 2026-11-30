module

public import Init

@[expose] public section
namespace RKResearch.ERK12GaussOrigin

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def roots : List Int := [37,47,51,143,147,157]

def leg6 (x : Int) : Int :=
  924*x^6-2772*x^5+3150*x^4-1680*x^3+420*x^2-42*x+1

def inv : Nat → Int
  | 1 => 1
  | 2 => 97
  | 3 => 129
  | 4 => 145
  | 5 => 116
  | 6 => 161
  | _ => 0

def subsets : List Int → List (List Int)
  | [] => [[]]
  | a::xs => let t := subsets xs; t ++ t.map (a::·)

def timesRoot (a : Int) : List Int → List Int
  | [] => []
  | x::xs => (-a*x)::go x xs
where
  go (prev : Int) : List Int → List Int
    | [] => [prev]
    | x::xs => (prev-a*x)::go x xs

def poly (xs : List Int) : List Int :=
  xs.foldl (fun f a => timesRoot a f) [0,1]

def primitive (p : List Int) (x : Int) : Int :=
  (((List.range p.length).zip p).foldl
    (fun s (i,a) => s+a*x^(i+1)*inv (i+1)) 0)%193

def residues : List Int :=
  ((subsets roots).filter fun s => decide (s.length≤4)).flatMap fun s =>
    (roots.filter fun x => !(s.contains x)).map (primitive (poly s))

theorem splitReceipt :
    roots.Nodup ∧ roots.map (fun x => leg6 x % 193)=[0,0,0,0,0,0] ∧
    (924:Int)%193≠0 ∧
    (List.range 6).all (fun j => (Int.ofNat (j+1)*inv (j+1))%193==1)=true := by
  decide

theorem fixedGaussGate :
    residues.length=186 ∧ residues.all (·!=0)=true ∧
    residues.foldl (fun a b => (a*b)%193) 1=64 := by decide

end RKResearch.ERK12GaussOrigin

#print axioms RKResearch.ERK12GaussOrigin.fixedGaussGate

