module
public import SDIRKSevenSingularSquareTape
public import SDIRKSevenProgramMorphism
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

variable {A : Type u} {B : Type v} [Arithmetic A] [Arithmetic B]
variable (f : ProgramMap A B)
attribute [local simp] ProgramMap.add ProgramMap.mul ProgramMap.neg ProgramMap.int
  ProgramMap.num ProgramMap.power ProgramMap.sub ProgramMap.horner_map

theorem singularHorner_map (z u : A) (a : List (List Int)) :
    f.f (singularHorner z u a)=singularHorner (f.f z) (f.f u) a :=
  f.bihorner_map _ _ _

theorem ghostSum_map (a : List A) : f.f (ghostSum a)=ghostSum (a.map f.f) := by
  induction a with
  | nil => simp [ghostSum]
  | cons c r ih =>
    change f.f (c+ghostSum r)=f.f c+ghostSum (r.map f.f)
    rw [f.add,ih]

theorem ghostProd_map (a : List A) : f.f (singularProd a)=singularProd (a.map f.f) := by
  induction a with
  | nil => simp [singularProd]
  | cons c r ih =>
    change f.f (c*singularProd r)=f.f c*singularProd (r.map f.f)
    rw [f.mul,ih]

theorem ghostBeta_map {m n : Nat} (z : A) (h : Fin m→A) (k : Fin n→A) (d : Nat) :
    f.f (ghostBeta z h k d)=ghostBeta (f.f z) (fun i=>f.f (h i)) (fun j=>f.f (k j)) d := by
  unfold ghostBeta
  simp only [ghostSum_map,List.map_ofFn,Function.comp_def,ProgramMap.mul,ProgramMap.power,ProgramMap.num]

theorem ghostAdvance_map (h : Fin 3→A) (i : Fin 4) :
    f.f (ghostAdvance h i)=ghostAdvance (fun j=>f.f (h j)) i := by
  unfold ghostAdvance
  split_ifs <;> simp

theorem ghostBank_map (scaled : Bool) (u : A) (i : Fin 3) :
    f.f (ghostBank scaled u i)=ghostBank scaled (f.f u) i := by
  cases scaled <;> unfold ghostBank <;> split_ifs <;> simp

theorem ghostFront_map (front : Bool) (u : A) (i : Fin 3) :
    f.f ((if front then ghostBank false u else simpleZBank) i)=
      (if front then ghostBank false (f.f u) else simpleZBank) i := by
  cases front
  · simp only [Bool.false_eq_true,↓reduceIte]
    unfold simpleZBank
    split_ifs <;> simp
  · exact ghostBank_map f false u i

theorem singularTapeScale_map (front : Bool) (z u v : A) :
    f.f (singularTapeScale front z u v)=singularTapeScale front (f.f z) (f.f u) (f.f v) := by
  unfold singularTapeScale
  simp only [ghostBeta_map,ghostAdvance_map,ghostBank_map,ghostFront_map]

theorem singularTapeNodes_map (front : Bool) (z u v : A) (i : Fin 7) :
    f.f (singularTapeNodes front z u v i)=singularTapeNodes front (f.f z) (f.f u) (f.f v) i := by
  have r : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 := by omega
  rcases r with e|e|e|e|e|e|e <;>
    simp [singularTapeNodes,e,singularTapeScale_map,ghostBeta_map,ghostAdvance_map,ghostBank_map,
      ghostFront_map]
  split_ifs <;> simp

theorem singularCoeffProduct_map (a b : List A) :
    (coeffProduct a b).map f.f=coeffProduct (a.map f.f) (b.map f.f) := by
  induction a with
  | nil => simp [coeffProduct]
  | cons c a ih =>
    change (addCoeffs (b.map (fun x=>c*x)) (numR 0::coeffProduct a b)).map f.f=
      addCoeffs ((b.map f.f).map (fun x=>f.f c*x)) (numR 0::coeffProduct (a.map f.f) (b.map f.f))
    simp only [f.addCoeffs_map,List.map_map,List.map_cons,Function.comp_def,ProgramMap.mul,ProgramMap.num,ih]

theorem fixedNodal_map (a : List A) :
    (fixedNodalCoeffs a).map f.f=fixedNodalCoeffs (a.map f.f) := by
  induction a with
  | nil => simp [fixedNodalCoeffs]
  | cons c a ih =>
    change (coeffProduct [-c,numR 1] (fixedNodalCoeffs a)).map f.f=
      coeffProduct [-f.f c,numR 1] (fixedNodalCoeffs (a.map f.f))
    simp [singularCoeffProduct_map,ih]

private theorem fixedGetD_map (a : List A) (i : Nat) :
    f.f (a[i]?.getD (numR 0))=(a.map f.f)[i]?.getD (numR 0) := by
  rw [List.getElem?_map]
  cases a[i]? <;> simp

theorem fixedMeanSix_map (z : A) (a : List A) :
    f.f (fixedMeanSix z a)=fixedMeanSix (f.f z) (a.map f.f) := by
  unfold fixedMeanSix
  simp only [ghostSum_map,List.map_ofFn,Function.comp_def,ProgramMap.mul,ProgramMap.power,
    ProgramMap.num,fixedGetD_map,fixedNodal_map]

theorem singularTapeW_map (H : A) (X : Fin 7→A) (i : Fin 7) :
    f.f (singularTapeW H X i)=singularTapeW (f.f H) (fun j=>f.f (X j)) i := by
  simp [singularTapeW,fixedMeanSix_map,List.map_map,Function.comp_def]

theorem singularTapeD_map (X : Fin 7→A) (i : Fin 7) :
    f.f (singularTapeD X i)=singularTapeD (fun j=>f.f (X j)) i := by
  simp [singularTapeD,ghostProd_map,List.map_map,Function.comp_def]

theorem singularSquareBody_map (X W : Fin 7→A) (k p q : A) :
    f.f (singularSquareBody X W k p q)=
      singularSquareBody (fun j=>f.f (X j)) (fun j=>f.f (W j)) (f.f k) (f.f p) (f.f q) := by
  simp only [singularSquareBody,singularCache_eq,ghostSum_map,List.map_map,Function.comp_def,
    ProgramMap.mul,ProgramMap.power,ghostProd_map,singularTapeD_map,
    singularTapeR,singularTapeM,ProgramMap.sub,ProgramMap.add,ProgramMap.neg]

theorem singularGateTape_map (front : Bool) (z u v : A) :
    f.f (singularGateTape front z u v)=singularGateTape front (f.f z) (f.f u) (f.f v) := by
  unfold singularGateTape
  simp only [singularCache_eq]
  rw [singularSquareBody_map]
  cases front <;>
    simp [singularTapeScale_map,singularTapeW_map,singularTapeNodes_map,singularTapeK,
      singularTapePhi₂,singularTapePhi₃]

theorem singularGuardTape_map (front : Bool) (z u v : A) :
    f.f (singularGuardTape front z u v)=singularGuardTape front (f.f z) (f.f u) (f.f v) := by
  simp [singularGuardTape,singularTapeScale_map,singularTapeW_map,singularTapeNodes_map,
    singularTapeK,ghostProd_map,List.map_map,Function.comp_def]

end RKResearch.Certified.MixedResidue.AAFour
end
