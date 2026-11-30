module

public import Init

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace ERK12TerminalFactors
def p : Nat := 181
def roots : List Nat := [52,81,91,101,130]
def D : List Nat := [180,20,61,119,32,132]
def ev (a : Nat) (P : List Nat) : Nat :=
  P.foldr (fun b s => (b+a*s)%p) 0
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | a::xs => (subsets xs) ++ (subsets xs).map (fun s => a::s)
def linMul (a : Nat) (P : List Nat) : List Nat :=
  List.zipWith (fun b c => (b+(p-a)*c)%p) (0::P) (P++[0])
def factor (xs : List Nat) : List Nat := xs.foldl (fun Q a => linMul a Q) [1]
def inv : List Nat := [0,1,91,121,136,145,151]
def integrateAt (k a : Nat) (P : List Nat) : Nat :=
  (P.zipIdx).foldl (fun s (c,i) =>
    (s+c*(a^(i+k+1)%p)*(inv[i+k+1]?.getD 0))%p) 0
noncomputable def values : List Nat :=
  ((subsets (0::roots)).filter (fun s => 1 ≤ s.length && s.length ≤ 4)).flatMap
    (fun sel => let args := 1::(roots.filter (fun a => !(sel.any (fun b => a == b))));
                let k := if sel.any (fun b => b == 0) then 0 else 1;
                args.map (fun a => integrateAt k a (factor sel)))

theorem checked :
    (List.range 12).all (fun i => p % (i+2) != 0) = true ∧
    D[5]?.getD 0 ≠ 0 ∧
    roots.all (fun a => ev a D == 0) = true ∧
    (List.range 6).all (fun i => (i+1)*(inv[i+1]?.getD 0)%p == 1) = true ∧
    values.length = 206 ∧ values.all (fun a => a != 0) = true ∧
    values.foldl (fun q a => q*a%p) 1 = 18 := by decide
#print axioms checked
end ERK12TerminalFactors
