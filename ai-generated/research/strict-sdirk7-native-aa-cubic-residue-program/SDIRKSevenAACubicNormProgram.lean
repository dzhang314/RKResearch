module
public import SDIRKSevenAAZWLeadProgram
public import SDIRKSevenAASecondaryDProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Program
variable {A : Type u} [Arithmetic A]

def normTapeSeed (s x : A) : A :=
  numR 2*s⇈2*(s ⊖ numR 1) ⊖ numR 2*s*(s ⊖ numR 2)*(numR 2*s ⊖ numR 1)*x +
    (s ⊖ numR 2)*(s ⊖ numR 1)⇈2*x⇈2

def normTapeLeg (j : Fin 2) (z x : A) : A :=
  if j=0 then
    numR 20*x⇈3 ⊖ numR 30*z*x⇈2 + numR 12*z⇈2*x ⊖ z⇈3
  else
    numR 70*x⇈4 ⊖ numR 140*z*x⇈3 + numR 90*z⇈2*x⇈2 ⊖ numR 20*z⇈3*x + z⇈4

def normTapeRawClock (s : A) (i : Fin 3) : A := numR 1 + (Int.ofNat i.val : A)*s

def normTapeClock (rear : Bool) (z s : A) (i : Fin 3) : A :=
  if rear then z ⊖ normTapeRawClock s i else normTapeRawClock s i

def normTapeOthers (i : Fin 3) (j : Fin 2) : Fin 3 :=
  if i=0 then if j=0 then 1 else 2
  else if i=1 then if j=0 then 0 else 2
  else if j=0 then 0 else 1

def normTapePair (i : Fin 3) : Fin 3×Fin 3 :=
  if i=0 then (0,1) else if i=1 then (0,2) else (1,2)

def normTapeDen (x : Fin 3→A) (i : Fin 3) : A :=
  (x i ⊖ x (normTapeOthers i 0))*(x i ⊖ x (normTapeOthers i 1))

def normTapeNum (x : Fin 3→A) (i k : Fin 3) : A :=
  if k=0 then x (normTapeOthers i 0)*x (normTapeOthers i 1)
  else if k=1 then -(x (normTapeOthers i 0)+x (normTapeOthers i 1)) else numR 1

def normTapeAll (v : Fin 3→A) : A := v 0*v 1*v 2
def normTapeExcept (v : Fin 3→A) (i : Fin 3) : A := v (normTapeOthers i 0)*v (normTapeOthers i 1)

def normTapeHead (s : A) (i : Fin 3) : A := normTapeSeed s (normTapeRawClock s i)
def normTapeH0 (s : A) : A := normTapeSeed s (numR 1)

def normTapeBankDen (rear : Bool) (z s : A) : A :=
  normTapeAll (normTapeDen (normTapeClock rear z s))*normTapeH0 s*normTapeAll (normTapeHead s)

def normTapeBankLeg (rear : Bool) (z s : A) (j : Fin 2) (k : Fin 3) : A :=
  let x := normTapeClock rear z s
  let h := normTapeHead s
  let d := normTapeDen x
  let w := fun i=>normTapeExcept d i*normTapeExcept h i*
    (normTapeLeg j z (x i)*(normTapeH0 s)⇈2)*normTapeNum x i k
  w 0+w 1+w 2

def normTapeAffine (z u v : A) (j : Fin 2) (k : Fin 3) : A×A :=
  (normTapeBankDen false z u*normTapeBankLeg true z v j k,
   -(normTapeBankDen true z v*normTapeBankLeg false z u j k))

def normTapeAffProd (a b : A×A) (k : Fin 3) : A :=
  if k=0 then a.1*b.1 else if k=1 then a.1*b.2+a.2*b.1 else a.2*b.2

def normTapeRow (z u v : A) (i j : Fin 3) : A :=
  let d := normTapePair i
  normTapeAffProd (normTapeAffine z u v 0 d.1) (normTapeAffine z u v 1 d.2) j ⊖
  normTapeAffProd (normTapeAffine z u v 0 d.2) (normTapeAffine z u v 1 d.1) j

def normTapeDet (z u v : A) : A :=
  let M := normTapeRow z u v
  M 0 0*(M 1 1*M 2 2 ⊖ M 1 2*M 2 1) ⊖
  M 0 1*(M 1 0*M 2 2 ⊖ M 1 2*M 2 0) +
  M 0 2*(M 1 0*M 2 1 ⊖ M 1 1*M 2 0)

@[implicit_reducible] def normQuadOps (s w : A) : Arithmetic (A×A) where
  intCast := fun n=>((n:A),numR 0)
  add := fun x y=>(x.1+y.1,x.2+y.2)
  mul := fun x y=>
    (x.1*y.1 ⊖ w*x.2*y.2, x.1*y.2+x.2*y.1+s*x.2*y.2)
  neg := fun x=>(-x.1,-x.2)
  inv := fun _=>(numR 0,numR 0)

def normTapeOfChosen (z s w : A) : A :=
  letI : Arithmetic (A×A) := normQuadOps s w
  let q := normTapeDet (z,numR 0) (numR 0,numR 1) (s,-(numR 1:A))
  q.1⇈2+s*q.1*q.2+w*q.2⇈2

def jointNormTape (z s w : A) : A :=
  let b := List.ofFn (fun i : Fin 4=>bihorner z s (bareCoeffs i))
  coeffEvalTape w b + normTapeOfChosen z s w
where
  coeffEvalTape (x : A) (a : List A) : A := a.foldr (fun c r=>c+x*r) (numR 0)

end Program
end RKResearch.Certified.MixedResidue.AAFour
end
