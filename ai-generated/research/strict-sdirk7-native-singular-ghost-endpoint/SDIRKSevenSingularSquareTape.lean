module
public import SDIRKSevenSingularFixedProgram
public import SDIRKSevenAALeaderProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Tape
variable {A : Type u} [Arithmetic A]

def singularHorner (z u : A) (a : List (List Int)) : A :=
  bihorner u z (a.map (fun c=>c.take 2))

def singularTapeScale (front : Bool) (z u v : A) : A :=
  let h := if front then ghostBank false u else simpleZBank
  ghostBeta z h (ghostAdvance (ghostBank false v)) 0

def singularTapeNodes (front : Bool) (z u v : A) (i : Fin 7) : A :=
  let h := if front then ghostBank false u else simpleZBank
  let k := ghostBank false v
  let t := singularTapeScale front z u v
  match i.val with
  | 0 => t*(numR 1+u)
  | 1 => t*(if front then numR 1+numR 2*u else numR 3 ⊖ u)
  | 2 => z*ghostBeta z h (ghostAdvance k) 1
  | 3 => z*ghostBeta z (ghostAdvance h) k 1
  | 4 => t*(z ⊖ numR 1 ⊖ numR 2*v)
  | 5 => t*(z ⊖ numR 1 ⊖ v)
  | _ => t*(z ⊖ numR 1)

def singularPeers : List (Fin 7) := [0,1,2,3,4,5,6]
def singularPeerCut (i : Fin 7) : List (Fin 7) := singularPeers.erase i

def singularProd (xs : List A) : A := xs.foldr (fun a b=>a*b) (numR 1)

def singularTapeW (H : A) (X : Fin 7→A) (i : Fin 7) : A :=
  fixedMeanSix H ((singularPeerCut i).map X)

def singularTapeD (X : Fin 7→A) (i : Fin 7) : A :=
  singularProd ((singularPeerCut i).map (fun j=>X i ⊖ X j))

def singularTapeK (v : A) : A := numR 1+numR 2*v ⊖ v*v

def singularTapePhi₂ (u : A) : A := numR 2*u
def singularTapePhi₃ (front : Bool) (u : A) : A :=
  if front then u+numR 2 else numR 4 ⊖ numR 2*u

def singularTapeR (X W : Fin 7→A) (k : A) (i : Fin 7) : A :=
  (X 6 ⊖ X i)*((-k)*W 5)+(X i ⊖ X 5)*(-W 6)

def singularTapeM (X W R : Fin 7→A) (p q : A) (i : Fin 7) : A :=
  (X 1 ⊖ X i)*W 0*p*R 1+(X i ⊖ X 0)*W 1*q*R 0

/-- Evaluate each of the seven physical positions once. The checker would
otherwise re-form the cardinal polynomial on every term of the square. -/
def singularCache {n : Nat} (f : Fin n→A) : Fin n→A :=
  let a := (List.ofFn f).toArray
  fun i => a[i.val]'(by simpa [a] using i.isLt)

@[simp] theorem singularCache_eq {n : Nat} (f : Fin n→A) : singularCache f=f := by
  funext i
  simp [singularCache]

def singularSquareBody (X W : Fin 7→A) (k p q : A) : A :=
  let R := singularCache (singularTapeR X W k)
  let M := singularCache (singularTapeM X W R p q)
  let D := singularCache (singularTapeD X)
  ghostSum (singularPeers.map (fun i=>
    (R i⇈2)*(M i⇈2)*singularProd ((singularPeerCut i).map (fun j=>D j*W j))))

def singularGateTape (front : Bool) (z u v : A) : A :=
  let T := singularTapeScale front z u v
  let X := singularCache (singularTapeNodes front z u v)
  let W := singularCache (singularTapeW (z*T) X)
  singularSquareBody X W (singularTapeK v) (singularTapePhi₂ u) (singularTapePhi₃ front u)

def singularGuardTape (front : Bool) (z u v : A) : A :=
  let T := singularTapeScale front z u v
  let X := singularCache (singularTapeNodes front z u v)
  let W := singularCache (singularTapeW (z*T) X)
  T*singularTapeK v*singularProd (singularPeers.map W)
end Tape

end RKResearch.Certified.MixedResidue.AAFour
end
