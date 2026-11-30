module

public import PowersData
public import Catalogue

/-! Literal weighted words and scalar source gates. Leading clock
multiplications are represented by checked powers, not repeated data. -/

@[expose] public section
namespace ERK12Native.Attach
open QuadPacked Lean.Grind SourceBudget
open ERK12Native.Root
noncomputable section

abbrev Tape := Word→Nat→Reading
abbrev ColSupport := Nat→List Nat

def splitClock : Word→Nat×Word
  | false::w => ((splitClock w).1+1,(splitClock w).2)
  | w => (0,w)

def unitFmt (v : Reading) : Fmt := Fmt.of v

def weightedFmt (A : Tape) (w : Word) (i : Nat) : Fmt :=
  let p := splitClock w
  if p.1=0 then Fmt.of (A p.2 i)
  else product (powers (rawClockId i) p.1) (A p.2 i)

def prodFmt (a b : Fmt) : Fmt := Fmt.mul s2Den s2Num a b

def colChecked (j : Nat) (ls : List Nat) : Bool :=
  decide ls.Nodup &&
  ls.all (· < 20) &&
  (List.range 20).all fun i=>if ls.contains i then true else (tail i j).eqCheck zeroRead

def lTerms (A : Tape) (col : ColSupport) (w : Word) (j : Nat) : List Fmt :=
  (col j).map fun i=>prodFmt (Fmt.of (tail i j)) (weightedFmt A w i)

def checkRec (ts : List Fmt) (result : Reading) (r : Recipe) : Bool :=
  (0 < result.den) && withSharesOK ts r.scale r.den &&
    r.cert.check rootPoly (share r.den (withShares ts r.scale)) (Fmt.of result)

def weightedStep (A : Tape) (col : ColSupport) (w : Word) (rec : List Recipe) : Bool :=
  (List.range 20).all fun j=>checkRec (lTerms A col w j) (A (true::w) j)
    (rec[j]?.getD recipeDefault)

def modes : Nat→List Int
  | 0 => HeadReplay.H0
  | 1 => HeadReplay.H1
  | 2 => 0::HeadReplay.H0
  | 3 => 0::0::HeadReplay.H0
  | 4 => 0::0::0::HeadReplay.H0
  | _ => HeadReplay.Kmid

def fourModes (k : Nat) : Nat := if k=0 then 0 else k+1
def midDen (k : Nat) : Int := if k=0 then 32 else 96

abbrev Forms := Nat→Nat→Bool→Reading

def modeTerms (k i : Nat) (primitive : Bool) : List Fmt :=
  (List.range 7).map fun j=>
    let a := HeadReplay.atC (modes k) j
    if primitive then scaled (powers i (j+1)) a (Int.ofNat (j+1))
    else scaled (powers i j) a 1

def sourceShort (A : Tape) (w : Word) (j : Nat) : List Fmt :=
  ((List.range 20).map fun i=>product (A (true::w) i) (powers (rawClockId i) j)) ++
  ((List.range 20).map fun i=>
    (prodFmt (weightedFmt A w i) (Fmt.of (powers (rawClockId i) (j+1)))) |>.scale (-1) (Int.ofNat (j+1)))

def sourceMode (A : Tape) (H : Forms) (w : Word) (k : Nat) : List Fmt :=
  ((List.range 20).map fun i=>product (A (true::w) i) (H k (rawClockId i) false)) ++
  ((List.range 20).map fun i=>
    (prodFmt (weightedFmt A w i) (Fmt.of (H k (rawClockId i) true))).scale (-1) 1)

def sourcePair (A : Tape) (H : Forms) (w : Word) (k : Nat) : List Fmt :=
  sourceMode A H (true::w) k ++
    (sourceMode A H w 5).map fun f=>f.scale 1 (midDen k)

def scalarTerms (k : Nat) : List Fmt :=
  (List.range 20).map fun i=>product (tailWeight i) (powers (rawClockId i) k)

def scalarWant (k : Nat) : Reading := ⟨([1],[]),Int.ofNat (k+1)⟩

structure Payments where
  short : List Recipe
  six : List Recipe
  seven : List Recipe
  pair : List Recipe

def checkPay (A : Tape) (H : Forms) (w : Word) (pay : Payments) : Bool :=
  (if w.length≤3 then (List.range (11-w.length)).all fun j=>
    checkRec (sourceShort A w j) zeroRead (pay.short[j]?.getD recipeDefault) else true) &&
  (if w.length≤4 ∨ w.head?≠some true then (List.range 2).all fun j=>
    checkRec (sourceMode A H w j) zeroRead (pay.six[j]?.getD recipeDefault) else true) &&
  (if w.length≤4 then (List.range 4).all fun j=>
    checkRec (sourceMode A H w (fourModes j)) zeroRead (pay.seven[j]?.getD recipeDefault) else true) &&
  (if w.length=4 then (List.range 2).all fun j=>
    checkRec (sourcePair A H w j) zeroRead (pay.pair[j]?.getD recipeDefault) else true)

def headWeightsZero : Bool :=
  (List.range 9).all fun i=>
    (⟨RawFold.rawB.terms[i]?.getD zpair,RawFold.rawB.den⟩ : Reading).eqCheck zeroRead

theorem headWeightsZeroOK : headWeightsZero=true := by decide +kernel

end
end ERK12Native.Attach
