module

public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.IntegerPolyClearedObservation

@[expose] public section

/-! Integer arithmetic for the constructor's denominator guard. No tableau or
word order is computed here. The separate soundness bridge identifies the scaled
factors with the constructor's twelve divisor residues. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard

open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct
open IntegerPolyRootReplay.RationalResidue (denominator)

def D : Nat := denominator ([1/13] ++ aSeed ++ mSeed)
def Dlambda : Nat := denominator lambdaSeed
def Du : Nat := denominator groupInverse

def ad : ZP := clearDen D aSeed
def md : ZP := clearDen D mSeed
def zd : ZP := clearDen D [0,1/13]
def ld : ZP := clearDen Dlambda lambdaSeed
def ud : ZP := clearDen Du groupInverse

def clocks : Array ZP :=
  #[[Int.ofNat D],[Int.ofNat (4*D)],[Int.ofNat (7*D)],ad,md,
    sub zd md,sub zd ad,sub zd [Int.ofNat (7*D)],sub zd [Int.ofNat (4*D)],
    sub zd [Int.ofNat D]]
def atClock (i : Nat) : ZP := clocks.getD i []
def zMul := mulZ P 28
def zProd := prodZ P 28

/-- Multiply a polynomial in the stage clock T by T-x. Coefficients are
already reduced integer polynomials in the selector y. -/
def timesLinear (x : ZP) : List ZP → List ZP
  | [] => []
  | a :: as => [scale (-1) (zMul x a)] ++
      ((a :: as).zip as).map (fun (b,c) => sub b (zMul x c)) ++
      [(a :: as).getLastD []]

def nodalNum (i : Nat) : List ZP :=
  (List.range 10).foldl (fun p j =>
    if i = j then p else timesLinear (atClock j) p) [[1]]

def diffNum (i : Nat) : ZP :=
  zProd ((List.range 10).filterMap fun j =>
    if i = j then none else some (sub (atClock i) (atClock j)))

def zPowers : Array ZP :=
  (List.range 9).foldl (fun a _ => a.push (zMul zd (a.getD (a.size-1) []))) #[[1]]

def momentNum (p : List ZP) : ZP :=
  p.zipIdx.foldl (fun out (v,j) =>
    add out (scale (Int.ofNat (2520/(j+1))) (zMul v (zPowers.getD j [])))) []

def diffDen : Nat := D^9
def wDen : Nat := 2520*diffDen
def spotDen : Nat := 2*D*Dlambda
def weightDen : Nat := wDen*spotDen

def weightNum (i : Nat) : ZP :=
  add (scale (Int.ofNat spotDen) (momentNum (nodalNum i)))
    (scale (Int.ofNat wDen) (zMul (sub (scale 2 (atClock i)) zd) ld))

def ellNum : ZP := sub (scale 17 ad) [Int.ofNat (54*D)]

def deltaNum : ZP :=
  let a2 := zMul ad ad
  let a3 := zMul ad a2
  let Hn := add (sub [Int.ofNat (18*D^2)] (scale (Int.ofNat (15*D)) ad))
    (scale 2 a2)
  let Fn := add (sub (add [-Int.ofNat (540*D^3)] (scale (Int.ofNat (990*D^2)) ad))
    (scale (Int.ofNat (285*D)) a2)) (scale 20 a3)
  sub (scale (-1) Fn) (zMul ellNum Hn)

def rawFactors : List ZP :=
  (List.range 5).map diffNum ++ (List.range 5).map weightNum ++ [ellNum,deltaNum,ud]

def totalDen : Nat := diffDen^5 * weightDen^5 * (6*D) * (30*D^3) * Du

def integerGuardCheck : Bool := check P 28 rawFactors totalDen

/-- A small constructor-independent fixture on the actual selected P:
its monic relation implies y·[-tail(P)] = P(0). -/
def selectorIntegerSmoke : Bool :=
  check P 28 [[0,1],scale (-1) (P.drop 1)] (P.headD 0).natAbs

theorem selectorIntegerSmoke_checked : selectorIntegerSmoke = true := by decide +kernel

end RKResearch.Certified.SDIRK8ACWordWitness.IntegerGuard
