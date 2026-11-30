module
public import Init

@[expose] public section

/-! # Integral coefficient check for additional hits on the mixed quartics -/
namespace RKResearch.Certified.MixedQuarticHits

abbrev UPoly := List Int
abbrev BPoly := List UPoly

def uadd : UPoly→UPoly→UPoly
  | [], b => b
  | a, [] => a
  | a::as,b::bs => (a+b)::uadd as bs

def uscale (k : Int) (a : UPoly) : UPoly := a.map (k*·)

def umul : UPoly→UPoly→UPoly
  | [], _ => []
  | c::cs, b => uadd (uscale c b) (0::umul cs b)

def trim (a : UPoly) : UPoly := (a.reverse.dropWhile (·==0)).reverse

def badd : BPoly→BPoly→BPoly
  | [], b => b
  | a, [] => a
  | a::as,b::bs => uadd a b::badd as bs

def insertFactor (x : UPoly) (q : BPoly) : BPoly :=
  badd ([]::q.map (uscale 3)) (q.map (umul (uscale (-1) x)))

def nodal3 (xs : List UPoly) : BPoly := xs.foldr insertFactor [[1]]

/-- These are three times the true fixed clocks, after the single quartic
center/rear collision has been removed from the label list. -/
def fixed3 (v : Nat) : List UPoly :=
  [[3], [if v=1 then -3 else -1,2], [-3*(1+2*(Int.ofNat v)),3],
    [-3*(1+(Int.ofNat v)),3],[-3,3]]

def quartic (v : Nat) : UPoly :=
  if v=1 then [360,-480,180,-24,1] else [120,-240,120,-20,1]

def mean420 (p : BPoly) : UPoly :=
  ((p.zip [420,210,140,105,84,70,60]).zipIdx).foldr
    (fun ((x,k),j) rest=>uadd (List.replicate j 0++uscale k x) rest) []

/-- Coefficients of the uniform mean times 420 of the six factors
3X minus their respective affine clock numerators. -/
def paidNodalMean (v i : Nat) : UPoly :=
  let xs:=fixed3 v
  mean420 (nodal3 (xs++[uadd [12] (uscale (-1) xs[i]!)]))

structure ReceiptRow where
  v : Nat
  i : Nat
  quotient : UPoly
  rem : UPoly
  bezoutF : UPoly
  bezoutR : UPoly
  constant : Int

def ReceiptRow.check (x : ReceiptRow) : Bool :=
  (x.constant != 0) &&
  (trim (paidNodalMean x.v x.i)==trim (uadd (umul (quartic x.v) x.quotient) x.rem)) &&
  (trim (uadd (umul x.bezoutF (quartic x.v)) (umul x.bezoutR x.rem))==[x.constant])

/-- The exceptional seven-label head/cardinal equation, multiplied by
420·3⁵. The outputs are its constant and linear term in the true s. -/
def originAffines (v : Nat) : UPoly × UPoly :=
  let f := nodal3 (fixed3 v)
  let f₀ := nodal3 (fixed3 v).tail
  let c := mean420 (badd ([]::f) (f.map (uscale (-3))))
  let w₀ := mean420 (badd ([]::[]::f₀.map (uscale 3)) ([]::f₀.map (uscale (-12))))
  let w₁ := mean420 (f₀.map (uscale 3))
  (uadd w₀ (uscale 2 c),uadd w₁ (uscale (-1) c))

def evalInt (z : Int) (p : UPoly) : Int := p.foldr (fun a y=>a+z*y) 0

def fixedCollisionCandidates (v : Nat) : List Int :=
  if v=1 then [0,2,3,4,6] else [2,4,6,8,14]

structure HeadRow where
  v : Nat
  sumQuotient : UPoly
  linearQuotient : UPoly
  linearRem : UPoly
  bezoutF : UPoly
  bezoutR : UPoly
  constant : Int

def HeadRow.check (r : HeadRow) : Bool :=
  let (a,b) := originAffines r.v
  let f := quartic r.v
  (r.constant != 0) &&
  (trim (uadd a (uscale 3 b))==trim (umul f r.sumQuotient)) &&
  (trim b==trim (uadd (umul f r.linearQuotient) r.linearRem)) &&
  (trim (uadd (umul r.bezoutF f) (umul r.bezoutR r.linearRem))==[r.constant]) &&
  ((fixedCollisionCandidates r.v).all (fun x=>evalInt x f != 0))

end RKResearch.Certified.MixedQuarticHits
end
