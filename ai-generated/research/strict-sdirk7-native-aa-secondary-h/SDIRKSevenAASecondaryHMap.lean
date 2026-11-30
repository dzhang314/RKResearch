module

public import SDIRKSevenAASecondaryHProgram
public import SDIRKSevenAASecondaryDBinding
public import SDIRKSevenAAPrimaryIdentity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Map
variable {A B : Type*} [Arithmetic A] [Arithmetic B]

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem qValues_map (h : ProgramMap A B) (s z : A) :
    (fun i=>h.f (qValues s z i))=qValues (h.f s) (h.f z) := by
  funext i
  simp [qValues]

def mapT (f : A→B) (t : Trio A) : Trio B := ⟨f t.r0,f t.r1,f t.r2⟩

theorem pStep_map (h : ProgramMap A B) (p : Fin 4→A) (t : Trio A) (c β : A) :
    mapT h.f (pStep p t c β)=pStep (fun i=>h.f (p i)) (mapT h.f t) (h.f c) (h.f β) := by
  simp [pStep,mapT]

theorem pReduce_map (h : ProgramMap A B) (p : Fin 4→A) (t : Trio A) (α : A) (cs : List A) :
    mapT h.f (pReduce p t α cs)=pReduce (fun i=>h.f (p i)) (mapT h.f t) (h.f α) (cs.map h.f) := by
  induction cs generalizing t α with
  | nil => rfl
  | cons c cs ih =>
    simp only [pReduce,List.map_cons]
    rw [ih,pStep_map,h.mul]

theorem dTop_map (h : ProgramMap A B) (z s : A) :
    mapT h.f (dTop z s)=dTop (h.f z) (h.f s) := by simp [dTop,mapT]

theorem dLow_map (h : ProgramMap A B) (z s : A) :
    (dLow z s).map h.f=dLow (h.f z) (h.f s) := by
  simp [dLow,List.map_reverse,List.map_map,Function.comp_def]

theorem pPseudo_map (h : ProgramMap A B) (z s : A) :
    mapT h.f (pPseudo z s)=pPseudo (h.f z) (h.f s) := by
  simp only [pPseudo,pReduce_map,qValues_map,dTop_map,dLow_map,ProgramMap.num]

theorem pTriple_map (h : ProgramMap A B) (t : Trio A) (i : Fin 4) :
    h.f (pTripleCoeffs t i)=pTripleCoeffs (mapT h.f t) i := by
  unfold pTripleCoeffs
  split <;> simp [mapT]

theorem pHDet_map (h : ProgramMap A B) (z s : A) :
    h.f (pHDet z s)=pHDet (h.f z) (h.f s) := by
  unfold pHDet
  rw [primaryDet_map,qValues_map]
  have e : (fun i=>h.f (pTripleCoeffs (pPseudo z s) i))=
      pTripleCoeffs (pPseudo (h.f z) (h.f s)) := by
    funext i
    rw [pTriple_map,pPseudo_map]
  rw [e]

end Map

section Identity
variable {R : Type*} [CommRing R]
local instance : Arithmetic R := ringArith R

@[simp] theorem secondaryZ_read (z s : R) : coeffBiv z s secondaryZ=z := by
  norm_num [coeffBivMap_apply,coeffEval,secondaryZ,List.foldr]

@[simp] theorem secondaryS_read (z s : R) : coeffBiv z s secondaryS=s := by
  norm_num [coeffBivMap_apply,coeffEval,secondaryS,List.foldr]

def aaProjectionH (z s : R) : R := pH z s

private theorem hPow (x : R) (n : Nat) : powR x n=x^n := by
  induction n with
  | zero => simp [powR,numR]
  | succ j ih => simp [powR,ih,pow_succ']

/-- The whole exact secondary coefficient calculation. No determinant
specialization, invertibility of a leading coefficient, or method
hypothesis is used in this identity. -/
theorem aa_secondary_pseudo_identity (receipt : secondaryHPassed=true) (z s : R) :
    pHDet z s= -1024*(qValues s z 3)^19*aaProjectionH z s := by
  letI : Arithmetic BivCoeff := bivArith
  let f := coeffBivMap z s
  have h := coeffBivMap_zero z s secondaryHDifference receipt
  change f.f (pHDet secondaryZ secondaryS+
    numR 1024*(qValues secondaryS secondaryZ 3 ⇈ 19)*pH secondaryZ secondaryS)=0 at h
  rw [f.add,f.mul,f.mul,f.num,pHDet_map,f.power] at h
  have v : f.f (qValues secondaryS secondaryZ 3)=qValues (f.f secondaryS) (f.f secondaryZ) 3 :=
    congrFun (qValues_map f secondaryS secondaryZ) 3
  rw [v] at h
  unfold pH at h
  rw [f.bihorner_map,
    show f.f secondaryZ=z from secondaryZ_read z s,
    show f.f secondaryS=s from secondaryS_read z s] at h
  change pHDet z s+numR 1024*(qValues s z 3 ⇈ 19)*aaProjectionH z s=0 at h
  norm_num [numR,hPow] at h
  linear_combination h

#print axioms aa_secondary_pseudo_identity

end Identity
end RKResearch.Certified.MixedResidue.AAFour
end
