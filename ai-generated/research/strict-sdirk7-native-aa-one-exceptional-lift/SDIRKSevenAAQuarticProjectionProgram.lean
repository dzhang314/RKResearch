module
public import SDIRKSevenAAPrimaryCoeffProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

variable {A : Type u} [Arithmetic A]

def quarticWedge (p q : Fin 5→A) (i j : Fin 5) : A :=
  p i*q j ⊖ p j*q i

def quarticBezoutCore (p q : Fin 5→A) (i j : Fin 4) : A :=
  let w := quarticWedge p q
  match i.val,j.val with
  | 0,0=>w 1 0 | 0,1=>w 2 0 | 0,2=>w 3 0 | 0,_=>w 4 0
  | 1,0=>w 2 0 | 1,1=>w 3 0+w 2 1 | 1,2=>w 4 0+w 3 1 | 1,_=>w 4 1
  | 2,0=>w 3 0 | 2,1=>w 4 0+w 3 1 | 2,2=>w 4 1+w 3 2 | 2,_=>w 4 2
  | _,0=>w 4 0 | _,1=>w 4 1 | _,2=>w 4 2 | _,_=>w 4 3

def quarticMinor3 (m : Fin 4→Fin 4→A) (i j k : Fin 4) : A :=
  m 1 i*(m 2 j*m 3 k ⊖ m 2 k*m 3 j) ⊖
    m 1 j*(m 2 i*m 3 k ⊖ m 2 k*m 3 i)+
    m 1 k*(m 2 i*m 3 j ⊖ m 2 j*m 3 i)

def quarticDet (p q : Fin 5→A) : A :=
  let m := quarticBezoutCore p q
  m 0 0*quarticMinor3 m 1 2 3 ⊖ m 0 1*quarticMinor3 m 0 2 3+
    m 0 2*quarticMinor3 m 0 1 3 ⊖ m 0 3*quarticMinor3 m 0 1 2

/-- The outer tape is the descending-elimination variable Z and
each entry is an ascending V coefficient list. -/
def excCol (p : BivCoeff) (i : Nat) : List Int := (p[i]?).getD []

def excPseudoStep (q r : BivCoeff) (j : Nat) : BivCoeff :=
  letI : Arithmetic BivCoeff := bivArith
  [excCol q 4]*r ⊖ (List.replicate (j-4) [] ++ ([excCol r j]*q))

def excPseudoReduce (q : BivCoeff) (r : BivCoeff) : Nat→BivCoeff
  | 0 => r
  | n+1 => excPseudoReduce q (excPseudoStep q r (4+n)) n

def excBivZero (p : BivCoeff) : Bool := p.all (fun r=>r.all (·==0))

end RKResearch.Certified.MixedResidue.AAFour
end
