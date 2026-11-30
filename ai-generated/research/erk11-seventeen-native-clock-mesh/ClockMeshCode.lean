module

public import CardCode

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards
set_option maxRecDepth 160000
set_option maxHeartbeats 0

def zeroAddr : Nat := 1304
def oneAddr : Nat := 10
def oneThirdAddr : Nat := 8
def wAddr : Nat := 4
def scaleAddr : Nat := 12
def mixAddr : Nat := 2380
def XIds : Array Nat := #[0, 1, 2, 9, 5, 3, 3]
def ratioIds : Array Nat := #[226, 2161, 2162, 2163, 2164, 2165, 2165]
def rawBIds : Array (Array Nat) := #[#[1304, 10, 2420, 2422, 2426, 1304], #[1304, 1304, 1304, 1304, 1304, 1304], #[1304, 1304, 2428, 2433, 2435, 1304], #[1304, 1304, 2439, 2442, 2452, 2456], #[1304, 1304, 2460, 2463, 2466, 2467], #[1304, 1304, 2473, 2474, 2481, 2482], #[1304, 1304, 2484, 2473, 2486, 2480]]
def mixBIds : Array (Array Nat) := #[#[1304, 10, 2420, 2422, 2426, 1304], #[1304, 1304, 1304, 1304, 1304, 1304], #[1304, 1304, 2428, 2433, 2435, 1304], #[1304, 1304, 2439, 2442, 2452, 2456], #[1304, 1304, 2460, 2463, 2466, 2467], #[1304, 1304, 2489, 2492, 2495, 2498], #[1304, 1304, 2499, 2500, 2501, 2502]]
def derivBIds : Array (Array Nat) := #[#[10, 2503, 2504, 2505, 1304], #[1304, 1304, 1304, 1304, 1304], #[1304, 2506, 2507, 2508, 1304], #[1304, 2509, 2510, 2511, 2512], #[1304, 2513, 2514, 2515, 2516], #[1304, 2517, 2518, 2519, 2520], #[1304, 2521, 2522, 2523, 2524]]
def NumCs : Array (Array (List Int)) := #[#[[1], [(-2), (-3)], [3, 1], [(-1)], [0]], #[[0], [0], [0], [0], [0]], #[[0], [0, 1], [(-2), (-1)], [1], [0]], #[[0], [0, (-1)], [2, 3], [(-18), (-5)], [1]], #[[0], [0, 1], [(-1), (-2)], [12, 5], [(-1)]], #[[0], [1, 1], [(-2), (-1)], [5, 1], [(-1)]], #[[0], [(-1)], [1, 1], [(-4), (-1)], [1]]]
def DenCs : Array (Array (List Int)) := #[#[[1], [0, 4], [0, 6], [0, 8], [1]], #[[1], [1], [1], [1], [1]], #[[1], [(-1), 1], [(-3), 3], [(-4), 4], [1]], #[[1], [(-4), 2], [(-12), 6], [(-96), 48], [(-24), 12]], #[[1], [(-8), 4], [(-12), 6], [(-96), 48], [(-24), 12]], #[[1], [0, 2, (-3), 1], [0, 2, (-3), 1], [0, 8, (-12), 4], [0, 8, (-12), 4]], #[[1], [2, (-3), 1], [0, 2, (-3), 1], [0, 8, (-12), 4], [0, 8, (-12), 4]]]

def refs (cs : Array Nat) : List Ref := cs.toList.map some
def divR (o : Arithmetic α) (a b : α) := o.mul a (o.inv b)
def subR (o : Arithmetic α) (a b : α) := o.add a (o.neg b)
def mixScalar (o : Arithmetic α) (w : α) :=
  divR o (o.neg (o.add (subR o (o.mul w w) (o.mul (o.lit 6 1) w)) (o.lit 4 1)))
    (o.mul w (subR o w (o.lit 2 1)))
def integerRef (cs : List Int) : List Ref := cs.map (fun n => arRef.lit n 1)
def sourceCoefficient (i j : Nat) : Ref :=
  divR arRef
    (Cards.ev arRef (some wAddr) (integerRef ((NumCs[i]!)[j]!)))
    (Cards.ev arRef (some wAddr) (integerRef ((DenCs[i]!)[j]!)))

def mixedCoefficient (i j : Nat) : Ref :=
  if i=5 then subR arRef (some (rawBIds[5]!)[j]!)
    (arRef.mul (some mixAddr) (some (rawBIds[6]!)[j]!))
  else if i=6 then arRef.mul (arRef.add (some oneAddr) (some mixAddr)) (some (rawBIds[6]!)[j]!)
  else some (rawBIds[i]!)[j]!

def derivativeCoefficient (i j : Nat) : Ref :=
  arRef.mul (arRef.lit (j+1) 1) (some (mixBIds[i]!)[j+1]!)

def accum (o : Arithmetic α) (init : α) : List α → α
  | [] => init
  | x::xs => accum o (o.add init x) xs

def selectedLow (i j : Nat) : Ref :=
  let own := Cards.ev arRef (some ratioIds[i]!) (refs (mixBIds[j]!))
  let loans := (List.range i).map fun k =>
    arRef.mul (some (idsA[i+7]!)[k+7]!)
      (Cards.ev arRef (some ratioIds[k]!) (refs (derivBIds[j]!)))
  subR arRef (arRef.mul (some scaleAddr) own) (accum arRef (some zeroAddr) loans)

theorem scale_gate : divR arRef (some oneThirdAddr) (some wAddr)=some scaleAddr := by decide +kernel
theorem mix_gate : mixScalar arRef (some wAddr)=some mixAddr := by decide +kernel
theorem ratios_gate :
    (List.range 7).all (fun i => decide (divR arRef (some XIds[i]!) (some scaleAddr)=some ratioIds[i]!))=true :=
  by decide +kernel

theorem mixed_gate :
    (List.range 7).all (fun i=>(List.range 6).all
      (fun j=>decide (mixedCoefficient i j=some (mixBIds[i]!)[j]!)))=true :=
  by decide +kernel
theorem deriv_gate :
    (List.range 7).all (fun i=>(List.range 5).all
      (fun j=>decide (derivativeCoefficient i j=some (derivBIds[i]!)[j]!)))=true :=
  by decide +kernel

theorem high_tap_7 :
    (List.range 7).all (fun j=>decide (selectedLow 0 j = some (idsA[7]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_7

theorem high_tap_8 :
    (List.range 7).all (fun j=>decide (selectedLow 1 j = some (idsA[8]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_8

theorem high_tap_9 :
    (List.range 7).all (fun j=>decide (selectedLow 2 j = some (idsA[9]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_9

theorem high_tap_10 :
    (List.range 7).all (fun j=>decide (selectedLow 3 j = some (idsA[10]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_10

theorem high_tap_11 :
    (List.range 7).all (fun j=>decide (selectedLow 4 j = some (idsA[11]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_11

theorem high_tap_12 :
    (List.range 7).all (fun j=>decide (selectedLow 5 j = some (idsA[12]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_12

theorem high_tap_13 :
    (List.range 7).all (fun j=>decide (selectedLow 6 j = some (idsA[13]!)[j]!))=true :=
  by decide +kernel
#print axioms high_tap_13

theorem raw_gate_0 :
    (List.range 5).all (fun j=>decide (sourceCoefficient 0 j = some (rawBIds[0]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_0

theorem raw_gate_1 :
    (List.range 5).all (fun j=>decide (sourceCoefficient 1 j = some (rawBIds[1]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_1

theorem raw_gate_2 :
    (List.range 5).all (fun j=>decide (sourceCoefficient 2 j = some (rawBIds[2]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_2

theorem raw_gate_3 :
    (List.range 5).all (fun j=>decide (sourceCoefficient 3 j = some (rawBIds[3]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_3

theorem raw_gate_4 :
    (List.range 5).all (fun j=>decide (sourceCoefficient 4 j = some (rawBIds[4]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_4

theorem raw_gate_5 :
    (List.range 5).all (fun j=>decide (sourceCoefficient 5 j = some (rawBIds[5]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_5

theorem raw_gate_6 :
    (List.range 5).all (fun j=>decide (sourceCoefficient 6 j = some (rawBIds[6]!)[j+1]!))=true :=
  by decide +kernel
#print axioms raw_gate_6

end ERKPhysical.ClockMesh
