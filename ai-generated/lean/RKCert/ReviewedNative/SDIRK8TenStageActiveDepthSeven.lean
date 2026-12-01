module

public import Init

/-! Target arithmetic and literal skipped-level coverage for the width-ten, order-eight depth restriction. -/
@[expose] public section
namespace RKCert.Portable.SDIRK8TenStageActiveDepthSeven
set_option maxRecDepth 2500
set_option maxHeartbeats 2000000
def atC (v : List Int) (j : Nat) : Int := v[j]?.getD 0
def step (g : Int) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (j : Nat) =>
    (if j=0 then 0 else atC v (j-1)) - g*atC v j
def advance (g : Int) : Nat → List Int → List Int
  | 0, v => v
  | n+1, v => step g (advance g n v)
def mark (g : Int) (r : Nat) (v : List Int) : List Int :=
  (List.range (v.length+1)).map fun (j : Nat) =>
    (if j=0 then 0 else 6*(j : Int)*atC v (j-1)) -
    (6*g+(r : Int)*(1-2*g))*atC v j
def moment (v : List Int) : Int :=
  (List.range 8).foldl (fun z i => z + atC [40320,20160,6720,1680,336,56,8,1] i * atC v i) 0
def hor (a : List Int) (g : Int) : Int := a.foldr (fun h z => h+g*z) 0
def L : List Int := [1,-56,1176,-11760,58800,-141120,141120,-40320]
def P : List Int := [8,-336,4480,-22848,40320,-13440]
def pairOK (r s : Nat) (g : Int) : Bool :=
  let v := advance g (6-s) (mark g s (advance g (s-r-1) (mark g r (advance g r [1]))))
  moment v == (r : Int)*(6-(s : Int))*hor P g +
    4*(3-(r : Int))*(3-(s : Int))*hor L g
def skipped (skip j : Nat) : Nat := if j < skip then j else j+1
def maskOK (r s skip : Nat) : Bool := skipped skip r == r || skipped skip (s-1) == s
theorem allSkippedVertices :
    (List.range 7).all (fun r => (List.range 7).all (fun s =>
      (List.range 7).all (fun skip => decide (¬ (0 < r ∧ r < s ∧ s < 6)) || maskOK r s skip))) = true := by decide
theorem gridTall :
    (List.range 8).all (fun g => moment (advance g 7 [1]) == hor L g) = true := by decide
theorem gridPair12 : (List.range 8).all (fun g => pairOK 1 2 g) = true := by decide
theorem gridPair13 : (List.range 8).all (fun g => pairOK 1 3 g) = true := by decide
theorem gridPair14 : (List.range 8).all (fun g => pairOK 1 4 g) = true := by decide
theorem gridPair15 : (List.range 8).all (fun g => pairOK 1 5 g) = true := by decide
theorem gridPair23 : (List.range 8).all (fun g => pairOK 2 3 g) = true := by decide
theorem gridPair24 : (List.range 8).all (fun g => pairOK 2 4 g) = true := by decide
theorem gridPair25 : (List.range 8).all (fun g => pairOK 2 5 g) = true := by decide
theorem gridPair34 : (List.range 8).all (fun g => pairOK 3 4 g) = true := by decide
theorem gridPair35 : (List.range 8).all (fun g => pairOK 3 5 g) = true := by decide
theorem gridPair45 : (List.range 8).all (fun g => pairOK 4 5 g) = true := by decide
def base : Nat := 65536
def bounded : Nat → Nat → Nat → Bool
  | 0, _, z => z == 0
  | n+1, l, z => z == 0 || (decide (z % base < l) && bounded n l (z >>> 16))
def bez (f h u v a : Nat) : Bool :=
  bounded 8 11 f && bounded 8 11 h && bounded 8 11 u && bounded 8 11 v &&
  bounded 16 5000 a && (f*u+h*v == 1+11*a)
theorem tallUnit : bez 0x60001000a0005000a000a000a0001 0x2000500050002000300020001 0x2000300010001 0x50005000a00000000 0x200050009000c000b000a000a0007000300010000 = true := by decide
theorem twoMarksUnit : bez 0x60001000a0005000a000a000a0001 0x20005000a000300050008 0x40008000000010003 0xa000400040001000700090008 0x4000a001000120014001c001f001b0012000f000d0006 = true := by decide
end RKCert.Portable.SDIRK8TenStageActiveDepthSeven
end
