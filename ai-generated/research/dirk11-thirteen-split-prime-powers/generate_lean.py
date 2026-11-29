"""Emit Lean kernel checks for the scalar and exactness data of the full CRT tableau."""
from math import factorial
from verify import LIMITS, crt

t = crt(LIMITS)
m,a,b,c,bush,tall = (t[k] for k in ("characteristic","A","b","c","bush12_defect","tall12_defect"))
tall_inverse = pow(tall,-1,m)

def arr(it):
    return "#["+", ".join(map(str,it))+"]"

tv = [[1]*13]
for _ in range(11):
    tv.append([sum(x*y for x,y in zip(row,tv[-1],strict=True))%m for row in a])
stages = []
for i,row in enumerate(tv):
    stages.append(f"def tallState{i} : Array Nat := {arr(row)}")
    stages.append(f"theorem tall_at_{i} : tallRead {i} = tallState{i} := by")
    if i:
        stages.append(f"  change tallStep (tallRead {i-1}) = tallState{i}")
        stages.append(f"  rw [tall_at_{i-1}]")
    stages.append("  decide")
tall_cert = "\n".join(stages)

print(f"""import Init

/- Arithmetic of the largest CRT literal. Full rooted conditions are replayed separately. -/
namespace DIRK11SplitCRT

def m : Nat := {m}
def a : Array (Array Nat) := {arr(map(arr,a))}
def b : Array Nat := {arr(b)}
def c : Array Nat := {arr(c)}
def indices := List.range 13

def dot (x y : Array Nat) : Nat :=
  indices.foldl (fun z i => (z + x.getD i 0 * y.getD i 0) % m) 0

def scalar (n : Nat) : Nat :=
  indices.foldl (fun z i => (z + b.getD i 0 * ((c.getD i 0)^n % m)) % m) 0

def tallStep (v : Array Nat) := (indices.map (fun i => dot (a.getD i #[]) v)).toArray

def tallRead : Nat → Array Nat
  | 0 => Array.replicate 13 1
  | n+1 => tallStep (tallRead n)

def bush12 : Nat := (12 * scalar 11 + m - 1) % m
def tall12 : Nat := ({factorial(12)} * dot b (tallRead 11) + m - 1) % m

set_option maxHeartbeats 16000000
set_option maxRecDepth 16384

theorem modulus_factorization : m = {" * ".join(f"{p}^{k}" for p,k in LIMITS.items())} := by decide

theorem validated_rows : indices.all (fun i =>
    let row := a.getD i #[]
    ((row.foldl (·+·) 0) % m == c.getD i 0) &&
    indices.all (fun j => (j ≤ i) || (row.getD j 0 == 0))) = true := by decide

theorem diagonal : (a.getD 0 #[]).getD 0 0 = 0 ∧
    ((a.getD 1 #[]).getD 1 0 * {pow(a[1][1],-1,m)}) % m = 1 := by decide

theorem scalar_moments :
    (List.range 11).all (fun n => ((n+1)*scalar n)%m == 1) = true := by decide

{tall_cert}

theorem exactness : (tall12 * {tall_inverse}) % m = 1 := by
  unfold tall12
  rw [tall_at_11]
  decide

end DIRK11SplitCRT

#print axioms DIRK11SplitCRT.modulus_factorization
#print axioms DIRK11SplitCRT.validated_rows
#print axioms DIRK11SplitCRT.diagonal
#print axioms DIRK11SplitCRT.scalar_moments
#print axioms DIRK11SplitCRT.exactness""")
