module

public import SDIRKSevenAASecondaryDProgram
public import SDIRKSevenAACoeffEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

variable {R : Type*} [CommRing R]

def coeffTrivMap (z v u : R) : @ProgramMap TrivCoeff R trivArith (ringArith R) := by
  letI : Arithmetic BivCoeff := bivArith
  exact coeffListMap (coeffBivMap z v) u

abbrev coeffTriv (z v u : R) (p : TrivCoeff) : R :=
  @ProgramMap.f TrivCoeff R trivArith (ringArith R) (coeffTrivMap z v u) p

theorem coeffTriv_apply (z v u : R) (p : TrivCoeff) :
    coeffTriv z v u p=coeffEval (coeffBiv z v) u p := rfl

theorem coeffTriv_zero (z v u : R) (p : TrivCoeff)
    (h : p.all (fun b=>b.all (fun r=>r.all (fun c=>c==0)))=true) :
    coeffTriv z v u p=0 := by
  rw [coeffTriv_apply]
  apply coeffEval_of_zero _ _ _ _ h
  intro b hb
  exact coeffBivMap_zero z v b hb

@[simp] theorem coeffTriv_Z (z v u : R) : coeffTriv z v u trivZ=z := by
  norm_num [coeffTriv_apply,coeffBivMap_apply,coeffEval,trivZ,List.foldr]

@[simp] theorem coeffTriv_V (z v u : R) : coeffTriv z v u trivV=v := by
  norm_num [coeffTriv_apply,coeffBivMap_apply,coeffEval,trivV,List.foldr]

@[simp] theorem coeffTriv_U (z v u : R) : coeffTriv z v u trivU=u := by
  norm_num [coeffTriv_apply,coeffBivMap_apply,coeffEval,trivU,List.foldr]

section Map
variable {A B : Type*} [Arithmetic A] [Arithmetic B]

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem trihorner_map (h : ProgramMap A B) (z s w : A) (p : List (List (List Int))) :
    h.f (trihorner z s w p)=trihorner (h.f z) (h.f s) (h.f w) p := by
  induction p with
  | nil => simp [trihorner]
  | cons row p ih =>
    change h.f (bihorner z s row+w*trihorner z s w p)=
      bihorner (h.f z) (h.f s) row+h.f w*trihorner (h.f z) (h.f s) (h.f w) p
    simp [ih]

theorem pDGuard_map (h : ProgramMap A B) (u v : A) :
    h.f (pDGuard u v)=pDGuard (h.f u) (h.f v) := by
  simp [pDGuard,pKap,pNormalD]

end Map

#print axioms coeffTriv_zero
#print axioms trihorner_map

end RKResearch.Certified.MixedResidue.AAFour
end
