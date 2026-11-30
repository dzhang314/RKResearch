module

public import SDIRKSevenRepeatData
public import SDIRKSevenProgramMorphism

@[expose] public section

/-! # Structural field and residue projections of the very same repeat circuit -/
namespace RKResearch.Certified.MixedResidue
namespace ProgramMap

variable {A : Type u} {B : Type v} [Arithmetic A] [Arithmetic B] (h : ProgramMap A B)

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg ProgramMap.inv

@[simp] theorem fixedReads_map (z v a c : A) (i : Fin 6) :
    h.f (fixedReads z v a c i)=fixedReads (h.f z) (h.f v) (h.f a) (h.f c) i := by
  unfold fixedReads
  split <;> simp

@[simp] theorem rProduct_map (l : List A) : h.f (rProduct l)=rProduct (l.map h.f) := by
  induction l with
  | nil => simp [rProduct]
  | cons a l ih =>
    change h.f (a*rProduct l)=h.f a*rProduct (l.map h.f)
    rw [h.mul,ih]

@[simp] theorem meanNodal_map (z : A) (l : List A) :
    h.f (meanNodal z l)=meanNodal (h.f z) (l.map h.f) := by simp [meanNodal]

@[simp] theorem repeatSep_map (f : Fin 6→A) :
    h.f (repeatSep f)=repeatSep (h.f∘f) := by
  simp [repeatSep,List.map_map,Function.comp_def]

@[simp] theorem repeatWk_map (z : A) (f : Fin 6→A) :
    h.f (repeatWk z f)=repeatWk (h.f z) (h.f∘f) := by
  simp [repeatWk,List.map_map,Function.comp_def]

@[simp] theorem repeatCardinal_map (z : A) (f : Fin 6→A) (k : A) (i : Fin 6) :
    h.f (repeatCardinal z f k i)=repeatCardinal (h.f z) (h.f∘f) (h.f k) i := by
  simp [repeatCardinal,List.map_map,Function.comp_def]

@[simp] theorem repeatComp_map (f : Fin 6→A) (j : Fin 6) :
    h.f (repeatComp f j)=repeatComp (h.f∘f) j := by simp [repeatComp,Function.comp_def]

@[simp] theorem repeatKap_map (f : Fin 6→A) (j : Fin 6) :
    h.f (repeatKap f j)=repeatKap (h.f∘f) j := by simp [repeatKap,Function.comp_def]

@[simp] theorem repeatU_map (z : A) (f : Fin 6→A) (i j : Fin 6) :
    h.f (repeatU z f i j)=repeatU (h.f z) (h.f∘f) i j := by simp [repeatU,Function.comp_def]

@[simp] theorem repeatV_map (z v : A) (f : Fin 6→A) (i j : Fin 6) :
    h.f (repeatV z v f i j)=repeatV (h.f z) (h.f v) (h.f∘f) i j := by
  simp [repeatV,seedAt,samples,Function.comp_def]

@[simp] theorem repeatDet_map (z v : A) (f : Fin 6→A) (i : Fin 6) :
    h.f (repeatDet z v f i)=repeatDet (h.f z) (h.f v) (h.f∘f) i := by simp [repeatDet]

@[simp] theorem repeatCore_map (z v : A) (f : Fin 6→A) :
    (repeatCore z v f).map h.f=repeatCore (h.f z) (h.f v) (h.f∘f) := by
  simp [repeatCore,List.map_map,Function.comp_def]

theorem repeatGateProgram_map (z : A) :
    (repeatGateProgram z).map h.f=repeatGateProgram (h.f z) := by
  simp [repeatGateProgram,spacing,Function.comp_def]

end ProgramMap
end RKResearch.Certified.MixedResidue
end
