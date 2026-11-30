module
public import SDIRKSevenSingularUnitData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

/-- Equality of the raw, bounded coefficient lists; no trimming, quotient
isomorphism, or canonical-representative lemma is assumed. -/
def singularCacheEq (x y : SingularZVec) : Bool :=
  decide (x.val.map Subtype.val=y.val.map Subtype.val)

def singularCachePolyEq (x y : List SingularZVec) : Bool :=
  decide (x.map (fun a=>a.val.map Subtype.val)=y.map (fun a=>a.val.map Subtype.val))

def singularCacheBankList (xs : List (List SingularZVec)) (i : Fin 7) : List SingularZVec :=
  xs[i.val]?.getD []

def singularCacheBank (xs : List SingularZVec) (i : Fin 7) : SingularZVec :=
  xs[i.val]?.getD (singularZVecVal [])

structure SingularUnitCache where
  rel : SingularZVec
  a : SingularZVec
  b : SingularZVec
  v : SingularZVec
  T : SingularZVec
  X : Fin 7→SingularZVec
  H : SingularZVec
  K : SingularZVec
  P : SingularZVec
  Q : SingularZVec
  C : Fin 7→List SingularZVec
  E : Fin 7→SingularZVec
  W : Fin 7→SingularZVec
  D : Fin 7→SingularZVec
  R : Fin 7→SingularZVec
  M : Fin 7→SingularZVec
  DW : Fin 7→SingularZVec
  Sq : Fin 7→SingularZVec

@[implicit_reducible] def singularCacheOps (front : Bool) (rel : SingularZVec) :
    Arithmetic SingularZVec :=
  letI : Arithmetic SingularUVec := singularUOps (singularPrime front)
  gOps singularUVZero rel

section Parts
variable [Arithmetic SingularZVec]

def singularCacheZInput (front : Bool) (d : SingularUnitCertificate) : SingularZVec :=
  singularYVal front*numR d.leadInv

def singularCacheUInput (front : Bool) : SingularZVec :=
  gConst (singularUVal (singularPrime front))

def singularCacheHorner (front : Bool) (d : SingularUnitCertificate) (leader : Bool) : SingularZVec :=
  let g := singularGapRawData front
  singularHorner (singularCacheZInput front d) (singularCacheUInput front)
    (if leader then g.lead else g.const)

def singularCacheMean (coeff : List SingularZVec) (pow : Fin 7→SingularZVec) :
    SingularZVec :=
  ghostSum (List.ofFn (fun i : Fin 7=>
    coeff[i.val]?.getD (numR 0)*pow i*numR (420/(i.val+1))))

def singularCacheTerm (c : SingularUnitCache) (i : Fin 7) : SingularZVec :=
  (c.R i⇈2)*(c.M i⇈2)*singularProd ((singularPeerCut i).map c.DW)
end Parts

/-- The old program verbatim, with only its repeated monic-relation input
made explicit. The structural lemma identifies this with the old checker. -/
def singularUnitWithRel (front : Bool) (d : SingularUnitCertificate) (rel : SingularZVec) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front rel
  let z := singularCacheZInput front d
  let u := singularCacheUInput front
  let b := singularCacheHorner front d true
  let a := singularCacheHorner front d false
  let v := -a*singularZVecVal d.gapInv
  singularZIsOne front ((singularScaleInt front:SingularZVec)*numR d.leadInv) &&
  singularZIsOne front (b*singularZVecVal d.gapInv) &&
  singularZIsOne front (singularGuardTape front z u v*singularZVecVal d.guardInv) &&
  singularZIsOne front (singularGateTape front z u v*singularZVecVal d.squareInv)

def singularCacheCheckRel (front : Bool) (c : SingularUnitCache) : Bool :=
  singularCacheEq (singularYRel front) c.rel

def singularCacheCheckGap (front : Bool) (d : SingularUnitCertificate) (c : SingularUnitCache) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularCacheEq (singularCacheHorner front d false) c.a &&
  singularCacheEq (singularCacheHorner front d true) c.b &&
  singularCacheEq (-c.a*singularZVecVal d.gapInv) c.v

def singularCacheCheckCore (front : Bool) (d : SingularUnitCertificate) (c : SingularUnitCache) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  let z := singularCacheZInput front d
  let u := singularCacheUInput front
  singularCacheEq (singularTapeScale front z u c.v) c.T &&
  singularCacheEq (z*c.T) c.H &&
  singularCacheEq (singularTapeK c.v) c.K &&
  singularCacheEq (singularTapePhi₂ u) c.P &&
  singularCacheEq (singularTapePhi₃ front u) c.Q

def singularCacheCheckX (front : Bool) (d : SingularUnitCertificate) (c : SingularUnitCache)
    (i : Fin 7) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularCacheEq
    (singularTapeNodes front (singularCacheZInput front d) (singularCacheUInput front) c.v i) (c.X i)

def singularCacheCheckPower (front : Bool) (c : SingularUnitCache) (i : Fin 7) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularCacheEq (c.H⇈i.val) (c.E i)

def singularCacheCheckPoly (front : Bool) (c : SingularUnitCache) (i : Fin 7) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularCachePolyEq (fixedNodalCoeffs ((singularPeerCut i).map c.X)) (c.C i)

def singularCacheCheckW (front : Bool) (c : SingularUnitCache) (i : Fin 7) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularCacheEq (singularCacheMean (c.C i) c.E) (c.W i)

def singularCacheCheckAdjoints (front : Bool) (c : SingularUnitCache) (i : Fin 7) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularCacheEq (singularTapeD c.X i) (c.D i) &&
  singularCacheEq (singularTapeR c.X c.W c.K i) (c.R i) &&
  singularCacheEq (singularTapeM c.X c.W c.R c.P c.Q i) (c.M i) &&
  singularCacheEq (c.D i*c.W i) (c.DW i)

def singularCacheCheckTerms (front : Bool) (c : SingularUnitCache) (i : Fin 7) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularCacheEq (singularCacheTerm c i) (c.Sq i)

def singularCacheCheckFinal (front : Bool) (d : SingularUnitCertificate) (c : SingularUnitCache) : Bool :=
  letI : Arithmetic SingularZVec := singularCacheOps front c.rel
  singularZIsOne front ((singularScaleInt front:SingularZVec)*numR d.leadInv) &&
  singularZIsOne front (c.b*singularZVecVal d.gapInv) &&
  singularZIsOne front ((c.T*c.K*singularProd (singularPeers.map c.W))*singularZVecVal d.guardInv) &&
  singularZIsOne front (ghostSum (singularPeers.map c.Sq)*singularZVecVal d.squareInv)

def singularCacheAll7 (f : Fin 7→Bool) : Bool := (List.ofFn f).all id

/-- The scalar branch checks the original relation, both raw affine
coefficients, stride, scale, and all seven physical nodes. -/
def singularCacheScalars (front : Bool) (d : SingularUnitCertificate) (c : SingularUnitCache) : Bool :=
  singularCacheCheckRel front c && singularCacheCheckGap front d c &&
  singularCacheCheckCore front d c && singularCacheAll7 (singularCacheCheckX front d c)

/-- Powers and coefficient lists are checked separately before each
literal cardinal normal form is accepted. -/
def singularCacheCardinals (front : Bool) (c : SingularUnitCache) : Bool :=
  singularCacheAll7 (singularCacheCheckPower front c) &&
  singularCacheAll7 (singularCacheCheckPoly front c) &&
  singularCacheAll7 (singularCacheCheckW front c)

/-- Certify the adjoint normal forms, the seven summands, and finally
the four quotient inverse identities. -/
def singularCacheTerminal (front : Bool) (d : SingularUnitCertificate) (c : SingularUnitCache) : Bool :=
  singularCacheAll7 (singularCacheCheckAdjoints front c) &&
  singularCacheAll7 (singularCacheCheckTerms front c) && singularCacheCheckFinal front d c

end RKResearch.Certified.MixedResidue.AAFour
end
