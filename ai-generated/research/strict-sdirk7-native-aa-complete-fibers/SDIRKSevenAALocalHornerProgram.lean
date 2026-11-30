module
public import SDIRKSevenNormalizedVector
public import SDIRKSevenAASpectral101LargeParts

@[expose] public section
namespace RKResearch.Certified.MixedResidue.TowerVector

variable {A : Type u} [Arithmetic A]

/-- Literal multiplication by the monic quotient root is one shift,
not a general product. This Horner form works even in nonfields. -/
def normalizedHorner {d : Nat} (zero : A→Bool) (rel : Vec A d) : List A→Vec A d
  | [] => gEmpty d
  | x::xs => gAdd (gConst x) (gShift zero rel (normalizedHorner zero rel xs))

/-- Continue the same actual Horner chain with a supplied high block.
The base element is a computed high-block value, not a residue root. -/
def normalizedHornerFrom {d : Nat} (zero : A→Bool) (rel base : Vec A d) : List A→Vec A d
  | [] => base
  | x::xs => gAdd (gConst x) (gShift zero rel (normalizedHornerFrom zero rel base xs))

end RKResearch.Certified.MixedResidue.TowerVector

namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (normalizedVec normalizedHorner normalizedHornerFrom gOps fill gConst gRoot)

structure WholeZRows where
  fInverse : String
  hCofactor : List String
  qInverse : List String

abbrev WholeZV (a : Spectral101Entry) := TowerVector.Vec (Spectral101V a) 29

def wholeZColumn (a : Spectral101Entry) (t : List (List Int)) (i : Nat) : Spectral101V a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  horner (res101S a) (jetColumn t i)

abbrev wholeZFront (a : Spectral101Entry) (i : Fin 31) : Spectral101V a :=
  wholeZColumn a primaryFCoeffs i.val

abbrev wholeZRear (a : Spectral101Entry) (i : Fin 93) : Spectral101V a :=
  wholeZColumn a secondaryHCoeffs i.val

def wholeZInverse (a : Spectral101Entry) (r : WholeZRows) : Spectral101V a :=
  aaFLeadInvV a r.fInverse

def wholeZHeadPassed (a : Spectral101Entry) (r : WholeZRows) : Bool :=
  aaFLeadEntryPassed a r.fInverse

def wholeZRel (a : Spectral101Entry) (r : WholeZRows) : WholeZV a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  normalizedVec (wholeZFront a) (wholeZInverse a r)

@[implicit_reducible] def wholeZOps (a : Spectral101Entry) (r : WholeZRows) : Arithmetic (WholeZV a) :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  gOps (res101Zero a) (wholeZRel a r)

def wholeZDecode (a : Spectral101Entry) (rs : List String) : WholeZV a :=
  ⟨(rs.take 30).map (aaFLeadInvV a),by rw [List.length_map,List.length_take]; omega⟩

def wholeZHR (a : Spectral101Entry) : List (Spectral101V a) := List.ofFn (wholeZRear a)

def wholeZH (a : Spectral101Entry) (r : WholeZRows) : WholeZV a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  normalizedHorner (res101Zero a) (wholeZRel a r) (wholeZHR a)

def wholeZHStep (a : Spectral101Entry) (r : WholeZRows) (base : WholeZV a)
    (start n : Nat) : WholeZV a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  normalizedHornerFrom (res101Zero a) (wholeZRel a r) base (((wholeZHR a).drop start).take n)

def wholeZQLiteral : List Int := (qCoeffs (Fin.last 3)).headD []

def wholeZQ3 (a : Spectral101Entry) (r : WholeZRows) : WholeZV a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  normalizedHorner (res101Zero a) (wholeZRel a r) (wholeZQLiteral.map (fun v:Int=>(v:Spectral101V a)))

def wholeZPad (a : Spectral101Entry) (x : WholeZV a) : List (List Nat) :=
  letI : Arithmetic Nat := mod101Scalar
  letI : Arithmetic (Spectral101V a) := res101Ops a
  (fill x).map fill

def wholeZBezoutCheckAt (a : Spectral101Entry) (r : WholeZRows) (h : WholeZV a) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (WholeZV a) := wholeZOps a r
  wholeZPad a (h*wholeZDecode a r.hCofactor)==wholeZPad a ((gRoot 28) ⊖ gConst (res101Z a))

def wholeZBezoutPassed (a : Spectral101Entry) (r : WholeZRows) : Bool :=
  wholeZBezoutCheckAt a r (wholeZH a r)

def wholeZQLeaderPassed (a : Spectral101Entry) (r : WholeZRows) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  letI : Arithmetic (WholeZV a) := wholeZOps a r
  wholeZPad a (wholeZQ3 a r*wholeZDecode a r.qInverse)==wholeZPad a (numR 1)

def wholeZPassed (a : Spectral101Entry) (r : WholeZRows) : Bool :=
  wholeZHeadPassed a r && (wholeZBezoutPassed a r && wholeZQLeaderPassed a r)

end RKResearch.Certified.MixedResidue.AAFour
end
