module
public import SDIRKSevenAAQuarticProjectionProgram
public import SDIRKSevenAACubicNormProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Universal
variable {A : Type u} [Arithmetic A]

def exceptionTapeDet3 (m : Fin 3→Fin 3→A) : A :=
  m 0 0*(m 1 1*m 2 2 ⊖ m 1 2*m 2 1) ⊖
    m 0 1*(m 1 0*m 2 2 ⊖ m 1 2*m 2 0)+
    m 0 2*(m 1 0*m 2 1 ⊖ m 1 1*m 2 0)

def exceptionTapeRawD (k : Fin 2) (z u v : A) : A :=
  exceptionTapeDet3 (fun i j=>
    let x := normTapeRawClock u i
    let h := normTapeSeed u x
    if j=0 then h*h else
      if j=1 then h*normTapeSeed v (z ⊖ x) else normTapeLeg k z x)

def exceptionTapeRawProj (z u v : A) : A :=
  exceptionTapeRawD 0 z u v*exceptionTapeRawD 1 z v u+
  exceptionTapeRawD 1 z u v*exceptionTapeRawD 0 z v u

def exceptionTapeBankSeed (rear : Bool) (z s : A) (k : Fin 3) : A :=
  let x := normTapeClock rear z s
  let h := normTapeHead s
  let d := normTapeDen x
  let w := fun i=>normTapeExcept d i*normTapeExcept h i*(h i*h i)*normTapeNum x i k
  w 0+w 1+w 2

def exceptionTapeAffine (z u v : A) (c k : Fin 3) : A×A :=
  if c=2 then (normTapeBankDen true z v*exceptionTapeBankSeed false z u k,
    -(normTapeBankDen false z u*exceptionTapeBankSeed true z v k))
  else normTapeAffine z u v (if c=0 then 0 else 1) k

def exceptionFixedKeys (i : Fin 3) : Fin 3×Fin 3 :=
  match i.val with | 0=>(0,1) | 1=>(0,2) | _=>(2,0)

def exceptionTapeRow (z u v : A) (j k : Fin 3) : A :=
  let c := normTapePair (exceptionFixedKeys j).1
  let d := normTapePair (exceptionFixedKeys j).2
  let E := exceptionTapeAffine z u v
  normTapeAffProd (E c.1 d.1) (E c.2 d.2) k ⊖
    normTapeAffProd (E c.1 d.2) (E c.2 d.1) k

def exceptionTapeRank (z u v : A) : A :=
  exceptionTapeDet3 (exceptionTapeRow z u v)

/-- Exactly the same three rows; evaluate the eight affine entries
once, and share each native bank denominator across its columns. -/
def exceptionTapeRankShared (z u v : A) : A :=
  let f := normTapeBankDen false z u
  let r := normTapeBankDen true z v
  let leg (j : Fin 2) (k : Fin 3) : A×A :=
    (f*normTapeBankLeg true z v j k,-(r*normTapeBankLeg false z u j k))
  let sig (k : Fin 3) : A×A :=
    (r*exceptionTapeBankSeed false z u k,-(f*exceptionTapeBankSeed true z v k))
  let x0 := leg 0 0
  let x1 := leg 0 1
  let x2 := leg 0 2
  let y0 := leg 1 0
  let y1 := leg 1 1
  let y2 := leg 1 2
  let s0 := sig 0
  let s1 := sig 1
  let row (i k : Fin 3) :=
    match i.val with
    | 0 => normTapeAffProd x0 y2 k ⊖ normTapeAffProd x2 y0 k
    | 1 => normTapeAffProd x1 y2 k ⊖ normTapeAffProd x2 y1 k
    | _ => normTapeAffProd y0 s1 k ⊖ normTapeAffProd y1 s0 k
  exceptionTapeDet3 row

theorem exceptionTapeRankShared_eq (z u v : A) :
    exceptionTapeRankShared z u v=exceptionTapeRank z u v := rfl

end Universal

structure ExcExact where
  tag : Nat
  qScale : Nat
  zPower : Nat
  dScale : Nat
  detScale : Nat
  leadPower : Nat
  steps : Nat
  dMask : List Int
  detMask : List Int
  q : BivCoeff
  d : BivCoeff
  r : BivCoeff
  f : List Int

structure ExcModRows where
  fInv : Nat
  qInv : List Nat
  dF : List (List Nat)
  nF : List (List Nat)
  dR : List (List Nat)
  nR : List (List Nat)

def exceptionRawDiff (t : ExcExact) : BivCoeff :=
  letI : Arithmetic BivCoeff := bivArith
  exceptionTapeRawProj [[],[1]] (numR t.tag) [[0,1]] ⊖
    numR t.dScale*[t.dMask]*t.d

def exceptionPremDiff (t : ExcExact) : BivCoeff :=
  letI : Arithmetic BivCoeff := bivArith
  excPseudoReduce t.q t.d t.steps ⊖ t.r

def exceptionDetDiff (t : ExcExact) : List Int :=
  letI : Arithmetic Int := coeffIntArith
  letI : Arithmetic (List Int) := listArith Int
  let cp := @coeffProduct Int coeffIntArith
  let lhs := quarticDet (fun i=>excCol t.q i.val) (fun i=>excCol t.r i.val)
  let rhs := cp (cp (cp [Int.ofNat t.detScale] ((excCol t.q 4)⇈t.leadPower)) t.detMask) t.f
  addCoeffs lhs (rhs.map Int.neg)

def exceptionProjectionPassed (t : ExcExact) : Bool :=
  excBivZero (exceptionRawDiff t) && excBivZero (exceptionPremDiff t) &&
    (exceptionDetDiff t).all (·==0)

end RKResearch.Certified.MixedResidue.AAFour
end
