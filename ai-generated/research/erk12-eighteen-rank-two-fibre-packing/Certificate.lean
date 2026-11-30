module

public import Init

@[expose] public section

/- Finite split checks for the signed interpolation identity only. -/
namespace ERK12SignedMomentReplay

def p : Int := 181
def reduce (t : Int) : Int := t % p

def nodes (start n : Nat) : List Int :=
  (List.range n).map (fun i => Int.ofNat (start+i))

def hull (rs : List Int) (x : Int) : Int :=
  rs.foldl (fun z r => reduce (z * (x-r))) 1

def deriv (rs : List Int) (x : Int) : Int :=
  hull (rs.filter (fun r => r != x)) x

def pow (x : Int) (j : Nat) : Int :=
  (List.range j).foldl (fun z _ => reduce (z*x)) 1

def inv (x : Int) : Int := pow x 179

def actual (h d : List Int) (x : Int) : Int :=
  reduce (7 * inv (132 * hull d x * deriv h x))

def virtual (h d : List Int) (x : Int) : Int :=
  reduce (-7 * inv (132 * hull h x * deriv d x))

def bank (w : Int → Int) (xs : List Int) (j : Nat) : Int :=
  xs.foldl (fun z x => reduce (z + w x * pow x j)) 0

def gap (n m j : Nat) : Int :=
  let h := nodes 13 n
  let d := nodes 1 m
  reduce (bank (actual h d) h j - bank (virtual h d) d j)

def check (n m : Nat) : Bool :=
  ((List.range (n+m-1)).all (fun j => gap n m j == 0)) &&
    (gap n m (n+m-1) == reduce (7 * inv 132))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem split_samples :
    check 10 5 = true ∧ check 9 4 = true ∧ check 12 5 = true ∧
    check 11 4 = true ∧ check 10 3 = true := by
  decide

end ERK12SignedMomentReplay

