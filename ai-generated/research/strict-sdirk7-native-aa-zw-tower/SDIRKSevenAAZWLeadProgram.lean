module
public import SDIRKSevenAAZWLeadData
public import SDIRKSevenAASpectral101Program

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

def hexDigit (c : Char) : Nat :=
  if c.toNat<97 then c.toNat-48 else c.toNat-87

def hexResidues (n : Nat) (w : String) : List Nat :=
  let cs := w.toList.toArray
  (List.range n).map (fun i =>
    16*hexDigit (cs[2*i]?.getD '0')+hexDigit (cs[2*i+1]?.getD '0'))

def aaFLeadInvV (a : Spectral101Entry) (row : String) : Spectral101V a :=
  res101Vec a (hexResidues a.width row)

def aaFLeadV (a : Spectral101Entry) : Spectral101V a :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  horner (res101S a) (jetColumn primaryFCoeffs 30)

def aaFLeadEntryPassed (a : Spectral101Entry) (row : String) : Bool :=
  letI : Arithmetic (Spectral101V a) := res101Ops a
  res101EqualOne a (aaFLeadInvV a row * aaFLeadV a)

def aaFLeadTablePassed : Bool :=
  spectral101Entries.length==aaFLeadRows.length &&
    ((spectral101Entries.zip aaFLeadRows).all fun (a,r)=>aaFLeadEntryPassed a r)

end RKResearch.Certified.MixedResidue.AAFour
end
