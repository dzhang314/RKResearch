module
public import SDIRKSevenHiddenSpectralRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector RKResearch.Certified.CoefficientResultant
open scoped BigOperators Matrix

noncomputable section
set_option linter.style.haveILetI false
variable {K : Type*} [Field K] [CharZero K]
local instance : Arithmetic K := ringArith K
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic HiddenAlpha := hiddenAlphaArith
local instance : Arithmetic HiddenBeta := hiddenBetaArith
local instance (A : Type*) [Arithmetic A] : Arithmetic (List A) := listArith A

def hiddenBasisValue (a b : K) (i : Fin 6) : K := a^(i.val%3)*b^(i.val/3)

theorem hiddenBasis_read (a b : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (i : Fin 6) : (hiddenBRead a b ha hb).f (hiddenBasis i)=hiddenBasisValue a b i := by
  simp [hiddenBasis,hiddenBasisValue,ProgramMap.mul,ProgramMap.power,native_pow,
    hiddenBRead_a,hiddenBRead_root]

theorem hiddenCoordinates_read (a b : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (p : HiddenBeta) :
    (hiddenBRead a b ha hb).f p=∑ i : Fin 6,(hiddenBasisAt p i:K)*hiddenBasisValue a b i := by
  let f := hiddenARead a ha
  have F (q : HiddenAlpha) : f.f q=∑ j : Fin 3,(q.val[j.val]?.getD 0:K)*a^j.val := by
    change coeffEval (fun n : Int => (n:K)) a q.val=_
    exact coeffEval_fin_getD _ 0 Int.cast_zero a q.val 3 q.property
  change coeffEval f.f b p.val=_
  rw [coeffEval_fin_getD f.f (numR 0) (by rw [ProgramMap.num,native_num,Nat.cast_zero])
    b p.val 2 p.property]
  simp_rw [F]
  norm_num [Fin.sum_univ_succ,hiddenBasisAt,hiddenBasisValue]
  ring

theorem hiddenCoordinates_poly (a b z : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (p : HiddenZ) :
    coeffEval (hiddenBRead a b ha hb).f z p=
      ∑ i : Fin 6,coeffEval (fun n : Int => (n:K)) z (p.map (fun q=>hiddenBasisAt q i))*
        hiddenBasisValue a b i := by
  induction p with
  | nil => simp [coeffEval]
  | cons q p ih =>
    change (hiddenBRead a b ha hb).f q+z*coeffEval (hiddenBRead a b ha hb).f z p =
      ∑ i : Fin 6,((hiddenBasisAt q i:K)+z*coeffEval (fun n : Int => (n:K)) z
        (p.map (fun m=>hiddenBasisAt m i)))*hiddenBasisValue a b i
    rw [hiddenCoordinates_read,ih,Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by ring)

/-- Projection over the monic alpha/beta tower gives an integer norm
that vanishes at the original z. This proof does not require the
target evaluation of the coefficient tower to be injective. -/
theorem hiddenIntegerNorm_vanish (a b z : K) (ha : a^3-12*a^2+12*a+32=0) (hb : HiddenQuadratic a b)
    (r : Bool) (p : coeffEval (hiddenBRead a b ha hb).f z (hiddenTapeProjection r)=0) :
    coeffEval (fun n : Int => (n:K)) z (hiddenNormRaw r)=0 := by
  let bRead := hiddenBRead a b ha hb
  let Z := coeffListMap bRead z
  let ZI := coeffListMap (coeffIntMap K) z
  let q := hiddenTapeProjection r
  let M : Matrix (Fin 6) (Fin 6) K := Matrix.of (fun i j=>
    ZI.f ((q*[hiddenBasis i]).map (fun c=>hiddenBasisAt c j)))
  let x : Fin 6→K := hiddenBasisValue a b
  have eval : coeffEval (fun n : Int => (n:K)) z (hiddenNormRaw r)=M.det := by
    change ZI.f (sparseTapeDet (fun l : List Int=>l.all (·==0)) 6
      (fun i j=>(q*[hiddenBasis i]).map (fun c=>hiddenBasisAt c j)))=M.det
    refine sparseTapeDet_read ZI _ ?_ _ _
    intro l e
    exact coeffEval_of_zero (fun n : Int => (n:K)) z l (·==0) e
      (fun n hz=>by rw [beq_iff_eq.mp hz]; exact Int.cast_zero)
  have hp : Z.f q=0 := p
  have ker : M *ᵥ x=0 := by
    funext i
    change ∑ j : Fin 6,coeffEval (fun n : Int => (n:K)) z
      ((q*[hiddenBasis i]).map (fun m=>hiddenBasisAt m j))*hiddenBasisValue a b j=0
    rw [←hiddenCoordinates_poly a b z ha hb]
    change Z.f (q*[hiddenBasis i])=0
    rw [Z.mul,hp,zero_mul]
  rw [eval]
  apply det_zero_of_kernel_coordinate_one M x 0 (by norm_num [x,hiddenBasisValue]) ker

#print axioms hiddenIntegerNorm_vanish
end
end RKResearch.Certified.MixedResidue.AAFour
end
