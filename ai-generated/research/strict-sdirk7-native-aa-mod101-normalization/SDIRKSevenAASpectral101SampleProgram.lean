module
public import SDIRKSevenAASpectral101Program
public import SDIRKSevenAASpectral101SampleData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Evaluate the coefficient columns at the one literal sample (S=5). -/
def spectral101SampleColumn (rows : List (List Int)) (j : Nat) : Nat :=
  @horner Nat mod101Scalar spectral101Sample (jetColumn rows j)

def spectral101SampleF : Array Nat := (List.ofFn (fun j : Fin 31=>spectral101SampleColumn primaryFCoeffs j.val)).toArray

def spectral101SampleH : Array Nat := (List.ofFn (fun j : Fin 93=>spectral101SampleColumn secondaryHCoeffs j.val)).toArray

/-- Packed decimal storage affects only data size. The actual product
checker below uses exactly the decoded entries. -/
def spectral101SampleInverse : Array (Array Nat) :=
  (spectral101SampleInverseRows.map (fun row=>
    let c:=row.toList.toArray
    let digit:=fun n : Nat=>((c[n]?).getD '0').toNat-48
    (List.ofFn (fun j : Fin 122=>100*digit (3*j.val)+10*digit (3*j.val+1)+digit (3*j.val+2))).toArray)).toArray

def spectral101SampleInvEntry (inv : Array (Array Nat)) (i j : Fin 122) : Nat :=
  ((inv[i.val]?).getD #[])[j.val]?.getD 0

def spectral101ShiftAt (a : Array Nat) (d s j : Nat) : Nat :=
  if s≤j ∧ j≤s+d then (a[j-s]?).getD 0 else 0

def spectral101SampleAt (f h : Array Nat) (i j : Fin 122) : Nat :=
  if i.val<30 then spectral101ShiftAt h 92 i.val j.val
  else spectral101ShiftAt f 30 (i.val-30) j.val

def spectral101SampleDot (f h : Array Nat) (inv : Array (Array Nat)) (i j : Fin 122) : Nat :=
  ((List.ofFn (fun k : Fin 122=>spectral101SampleAt f h i k*spectral101SampleInvEntry inv k j)).sum)%101

def spectral101SamplePassed : Bool :=
  let f := spectral101SampleF
  let h := spectral101SampleH
  let inv := spectral101SampleInverse
  (List.ofFn fun i : Fin 122 =>
    (List.ofFn fun j : Fin 122 => spectral101SampleDot f h inv i j == (if i=j then 1 else 0)).all id).all id

end RKResearch.Certified.MixedResidue.AAFour
end
