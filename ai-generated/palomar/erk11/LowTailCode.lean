module

public import ClockMeshCode

@[expose] public section

namespace ERKPhysical.ClockMesh
open Cards
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def baseSix (o : Arithmetic α) (w : α) : Array α :=
  #[(divR o (o.mul w (o.add (subR o (o.mul (o.mul (o.lit (4) 1) w) w) (o.mul (o.lit (13) 1) w)) (o.lit (12) 1))) (o.lit (12) 1)),
    (o.mul (o.mul (o.mul (o.neg (o.lit (3) 4)) w) w) (subR o w (o.lit (2) 1))),
    (divR o (o.mul (o.mul w w) (subR o w (o.lit 1 1))) (o.lit (3) 1)),
    (divR o (o.mul (o.mul (o.mul (o.neg w) w) (subR o w (o.lit (3) 1))) (subR o w (o.lit 1 1))) (o.lit (12) 1)),
    (divR o (o.mul (o.mul (o.mul w w) (subR o w (o.lit (2) 1))) (subR o w (o.lit 1 1))) (o.lit (12) 1)),
    (o.lit 0 1)]

def baseSeven (o : Arithmetic α) (w : α) : Array α :=
  #[(divR o (subR o (o.add (subR o (o.mul (o.lit (4) 1) (o.mul (o.mul (o.mul (o.lit 1 1) w) w) w)) (o.mul (o.mul (o.lit (27) 1) w) w)) (o.mul (o.lit (38) 1) w)) (o.lit (12) 1)) (o.lit (12) 1)),
    (o.mul (o.mul (o.neg (o.lit (3) 4)) w) (o.add (subR o (o.mul w w) (o.mul (o.lit (6) 1) w)) (o.lit (4) 1))),
    (divR o (o.mul w (o.add (subR o (o.mul w w) (o.mul (o.lit (6) 1) w)) (o.lit (2) 1))) (o.lit (3) 1)),
    (divR o (o.mul (o.mul (o.neg w) (subR o w (o.lit 1 1))) (o.add (subR o (o.mul w w) (o.mul (o.lit (6) 1) w)) (o.lit (6) 1))) (o.lit (12) 1)),
    (divR o (o.mul (o.mul w (subR o w (o.lit (4) 1))) (o.mul (o.mul (o.lit 1 1) (subR o w (o.lit 1 1))) (subR o w (o.lit 1 1)))) (o.lit (12) 1)),
    (o.lit 1 1)]

def literalOldSeven (j : Nat) : Ref :=
  let w := some wAddr
  let rawV := (baseSeven arRef w)[j]!
  let rawU := (baseSix arRef w)[j]!
  arRef.mul (some scaleAddr)
    (divR arRef (arRef.add rawV (arRef.mul (some mixAddr) rawU))
      (arRef.add (some oneAddr) (some mixAddr)))

theorem old7Weights :
    (List.range 6).all (fun j=>decide (literalOldSeven j = some (idsA[6]!)[j]!))=true :=
  by decide +kernel
#print axioms old7Weights
end ERKPhysical.ClockMesh

