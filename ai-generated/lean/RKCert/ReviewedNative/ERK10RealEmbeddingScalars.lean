module

public import Init

@[expose] public section

namespace RKCert.ERK10RealEmbeddingScalars

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev Interval := Rat × Rat

def point (t : Rat) : Interval := (t,t)
def plus (a b : Interval) : Interval := (a.1+b.1,a.2+b.2)
def times (a b : Interval) : Interval :=
  let ac := a.1*b.1
  let ad := a.1*b.2
  let bc := a.2*b.1
  let bd := a.2*b.2
  (min (min ac ad) (min bc bd), max (max ac ad) (max bc bd))

def evalPoly (xs : List Rat) (x : Interval) : Interval :=
  xs.foldr (fun c y => plus (point c) (times x y)) (point 0)

def box (n : Int) : Interval :=
  ((n : Rat)/100000000000, ((n+1 : Int) : Rat)/100000000000)

def disc (linear constant : Interval) : Interval :=
  plus (times linear linear) (times (point (-4)) constant)

def sign (positive : Bool) (i : Interval) : Bool :=
  if positive then decide (i.1 > 0) else decide (i.2 < 0)

structure Provider where
  ns : List Int
  cubic : List Rat
  quadratic0 : List Rat
  quadratic1 : List Rat
  head0 : List Rat
  head1 : List Rat
  quadraticPositive : List Bool

def provider0 : Provider :=
  ⟨[22742621372, 53498211304, 83513172986],
  [(-32783621 / 322642930), (367029083 / 483964395), (-773152507 / 483964395), (1)],
  [(367029083 / 483964395), (-773152507 / 483964395), (1)],
  [(-773152507 / 483964395), (1), (0)],
  [(-18361038035088318158663960879502022379180177389635661672 / 759250450559634139717630018757281156573479243376021179985), (445235201981866865641858209298041620544146765200292679626 / 9870255857275243816329190243844655035455230163888275339805), (-24324692827586453133078789349945356233333512609235647632 / 1974051171455048763265838048768931007091046032777655067961)],
  [(156516205779687209224870461915960117344670823615056887486 / 759250450559634139717630018757281156573479243376021179985), (-48208038522070957114641707904385059346883478798053381808799 / 29610767571825731448987570731533965106365690491664826019415), (877922293393136582859201100914700688118820232131478995656 / 1974051171455048763265838048768931007091046032777655067961)],
  [true, true, true]⟩

def provider1 : Provider :=
  ⟨[25294755407, 57517952908, 85878720935],
  [(-57824 / 462795), (26431 / 30853), (-1561391 / 925590), (1)],
  [(26431 / 30853), (-1561391 / 925590), (1)],
  [(-1561391 / 925590), (1), (0)],
  [(31924677398722234672865444207349035180328 / 11924870213069486060240716480310456613315259), (30094589575130880556220188321685479218453 / 11924870213069486060240716480310456613315259), (696329082915322515338666321293922202960 / 11924870213069486060240716480310456613315259)],
  [(-13444548785642934895571285352209975658612609 / 632018121292682761192757973456454200505708727), (-608461407439399664209581892771044283199450711 / 632018121292682761192757973456454200505708727), (-14078589534305052941565402452727040443953520 / 632018121292682761192757973456454200505708727)],
  [true, true, true]⟩

def provider2 : Provider :=
  ⟨[-14298822073, 6098473268, 38583683578],
  [(362024293632 / 107600091571325), (-4342746664868 / 107600091571325), (-6538499207928 / 21520018314265), (1)],
  [(0), (1), (0)],
  [(-1 / 2), (-7 / 4), (0)],
  [(600533310811848535755896 / 1656898042453629385993135), (15483351450590556437871259 / 7953110603777421052767048), (-111763658802884956918940465 / 15906221207554842105534096)],
  [(-1781634760081514097296073 / 1656898042453629385993135), (-2140586597426614773624133 / 331379608490725877198627), (51894033327770654613961395 / 2651036867925807017589016)],
  [true, true, false]⟩

def centerFixedClocks : List Rat :=
  [(0), (1 / 8), (253 / 700), (253 / 388), (3 / 4), (1 / 20), (1 / 3), (17 / 39), (1 / 2), (1 / 2), (1)]

def checkBox (p : Provider) (n : Int) (s : Bool) : Bool :=
  let x := box n
  let lo := (evalPoly p.cubic (point x.1)).1
  let hi := (evalPoly p.cubic (point x.2)).1
  decide (lo*hi < 0) &&
  sign s (disc (evalPoly p.quadratic1 x) (evalPoly p.quadratic0 x)) &&
  sign true (disc (evalPoly p.head1 x) (evalPoly p.head0 x))

def checkProvider (p : Provider) : Bool :=
  (List.zip p.ns p.quadraticPositive).all (fun (n, s) => checkBox p n s)

theorem originalQ3ControlledSigns : checkProvider provider0 = true := by decide +kernel
theorem q2ControlledSigns : checkProvider provider1 = true := by decide +kernel
theorem centerControlledSigns : checkProvider provider2 = true := by decide +kernel

-- For two real roots these tests say 0 < sum < 2, product > 0,
-- and that the quadratic has positive value at one.
def intervalRootGate (linear constant : Interval) : Bool :=
  decide (linear.1 > -2) && decide (linear.2 < 0) &&
  decide (constant.1 > 0) && decide (1 + linear.1 + constant.1 > 0)

theorem centerQuadraticInStepReceipts :
    (let p := provider2
     let x := box 6098473268
     intervalRootGate (evalPoly p.quadratic1 x) (evalPoly p.quadratic0 x) &&
     intervalRootGate (evalPoly p.head1 x) (evalPoly p.head0 x)) = true := by decide +kernel

theorem centerFixedClockReceipts :
    (centerFixedClocks.length == 11 &&
      centerFixedClocks.all (fun x => decide (0 ≤ x ∧ x ≤ 1))) = true := by decide +kernel

end RKCert.ERK10RealEmbeddingScalars

#print axioms RKCert.ERK10RealEmbeddingScalars.originalQ3ControlledSigns
#print axioms RKCert.ERK10RealEmbeddingScalars.q2ControlledSigns
#print axioms RKCert.ERK10RealEmbeddingScalars.centerControlledSigns
#print axioms RKCert.ERK10RealEmbeddingScalars.centerQuadraticInStepReceipts
#print axioms RKCert.ERK10RealEmbeddingScalars.centerFixedClockReceipts
