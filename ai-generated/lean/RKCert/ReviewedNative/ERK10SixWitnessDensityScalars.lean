module

public import Init

@[expose] public section

namespace RKCert.ERK10SixWitnessDensityScalars

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def characterRows : List (Nat × List Nat) := [
  (19,[5,2,11,12,3,7,2,18,3,5,15,10,8]),
  (43,[6,42,17,25,3,7,26,35,16,34,14,17,33]),
  (47,[34,37,13,22,3,7,4,7,39,3,18,4,10]),
  (59,[17,38,27,32,3,7,11,54,30,18,12,1,58]),
  (73,[47,14,34,69,3,7,37,5,24,11,20,18,36]),
  (79,[40,14,37,22,3,7,53,66,45,76,46,67,16]),
  (89,[52,56,79,7,3,7,29,53,41,88,57,13,34]),
  (97,[21,55,24,10,3,7,29,18,49,22,41,96,67]),
  (101,[18,31,82,53,3,7,31,64,74,38,35,21,29]),
  (103,[64,65,57,51,3,7,31,74,9,34,40,79,17]),
  (113,[111,53,25,27,3,7,31,76,94,26,20,99,108]),
  (127,[14,29,10,17,3,7,42,90,12,34,46,17,16]),
  (137,[24,14,134,54,3,7,86,54,44,62,5,8,103])
]

def allUnits : Bool :=
  characterRows.all fun (p,x) => x.all fun a => a % p != 0

def masks : List Nat :=
  characterRows.map fun (p,x) =>
    x.foldl (fun m a =>
      2*m + if (List.range p).any (fun j => (j*j)%p == a) then 0 else 1) 0

def atBit (x b : Nat) : Bool := (x/2^b)%2 == 1

def rank : Nat → List Nat → Nat
  | 0, _ => 0
  | n+1, m =>
    match m.find? fun x => atBit x n with
    | none => rank n m
    | some t =>
      1 + rank n (m.map fun x => if atBit x n then Nat.xor x t else x)

theorem prime_residues_are_units : allUnits = true := by decide +kernel
theorem independent_quadratic_characters : rank 13 masks = 13 := by decide +kernel

abbrev State := Nat × Nat × Nat

def perm3 : List (Array Nat) :=
  [#[0,1,2],#[0,2,1],#[1,0,2],#[1,2,0],#[2,0,1],#[2,1,0]]

def space (e : Nat) (ord : Bool) : List State :=
  (List.range 3).flatMap fun i =>
    (if ord then (List.range 3).filter fun j => i != j else [0]).flatMap fun j =>
      (List.range e).map fun b => (i,j,b)

def action (e : Nat) (ord : Bool) (p : Array Nat) (s : Nat) (x : State) : State :=
  let (i,j,b) := x
  (p.getD i 0, if ord then p.getD j 0 else 0, Nat.xor b ((s/e^i)%e))

def powerAction (f : State → State) : Nat → State → State
  | 0, x => x
  | n+1, x => f (powerAction f n x)

def fixedCount (e : Nat) (ord : Bool) (k : Nat) : Nat :=
  let all := space e ord
  perm3.foldl (fun n p =>
    (List.range (e^3)).foldl (fun m s =>
      m + if all.any (fun x => powerAction (action e ord p s) k x == x)
        then 1 else 0) n) 0

theorem signed_pair_embedding_powers :
    (List.range 6).map (fun k => fixedCount 2 true (k+1)) = [7,32,15,32,7,48] :=
  by decide +kernel

theorem biquadratic_embedding_powers :
    (List.range 6).map (fun k => fixedCount 4 false (k+1)) = [85,256,117,256,85,384] :=
  by decide +kernel

def oldFractions : Array (Nat × Nat) :=
  #[(27459725363298054643,37872952896651264000),
    (6199994122321,6242697216000),
    (18736515212422303,22265110462464000),(1,1)]

def newFractions : Array (Nat × Nat) :=
  #[(570418511459699104540537,698074267791076098048000),
    (56141571850321,56184274944000),
    (42144451477335450637,45598946227126272000),(1,1)]

def densityReceipt : Bool :=
  (List.range 4).all fun i =>
    let (x,y) := oldFractions.getD i (0,1)
    let (a,b) := newFractions.getD i (0,1)
    let q := (#[7,32,15,32] : Array Nat).getD i 0
    let t := (#[85,256,117,256] : Array Nat).getD i 0
    decide ((b-a)*y*48*384 = (y-x)*(48-q)*(384-t)*b)

theorem four_coverage_fractions : densityReceipt = true := by decide +kernel

#print axioms RKCert.ERK10SixWitnessDensityScalars.prime_residues_are_units
#print axioms RKCert.ERK10SixWitnessDensityScalars.independent_quadratic_characters
#print axioms RKCert.ERK10SixWitnessDensityScalars.signed_pair_embedding_powers
#print axioms RKCert.ERK10SixWitnessDensityScalars.biquadratic_embedding_powers
#print axioms RKCert.ERK10SixWitnessDensityScalars.four_coverage_fractions
end RKCert.ERK10SixWitnessDensityScalars
