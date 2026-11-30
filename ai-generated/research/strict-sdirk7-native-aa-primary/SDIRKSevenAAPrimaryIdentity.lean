module

public import SDIRKSevenAACoeffEval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch
open RKResearch.Certified.CoefficientResultant
open RKResearch.Certified.Graded.SDIRKSeven.Border

noncomputable section

section Map
variable {A B : Type*} [Arithmetic A] [Arithmetic B]

attribute [local simp] ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem primaryDet_map (g : ProgramMap A B) (p q : Fin 4→A) :
    g.f (primaryDet p q)=primaryDet (fun i=>g.f (p i)) (fun i=>g.f (q i)) := by
  simp [primaryDet,wEdge]

end Map

section Ring
variable {R : Type*} [CommRing R]
local instance : Arithmetic R := ringArith R

theorem primaryDet_ring (p q : Fin 4→R) :
    primaryDet p q=cubicBezoutDet p q := by
  unfold cubicBezoutDet
  rw [Matrix.det_fin_three]
  norm_num [primaryDet,cubicBezout,coeffWedge,wEdge,subR]
  ring

theorem primaryZ4_read (z s : R) : coeffBiv z s primaryZ4=z^4 := by
  rw [coeffBivMap_apply]
  norm_num [coeffEval,primaryZ4,List.foldr]
  ring

theorem primaryF_read (z s : R) : coeffBiv z s primaryFCoeffs=aaProjectionF s z := rfl

end Ring

variable {K : Type*} [Field K] [CharZero K]

section Table
local instance : Arithmetic K := fieldOps K

private theorem coeffEval_horner (z : K) (p : List Int) :
    coeffEval (fun c:Int=>(c:K)) z p=horner z p := by
  induction p with
  | nil => simp [coeffEval,horner,numR]
  | cons a p ih =>
    change (a:K)+z*coeffEval (fun c:Int=>(c:K)) z p=(a:K)+z*horner z p
    rw [ih]

theorem coeffBiv_read (z s : K) (p : BivCoeff) :
    coeffBiv z s p=bihorner z s p := by
  rw [coeffBivMap_apply]
  induction p with
  | nil => simp [coeffEval,bihorner,numR]
  | cons row p ih =>
    change coeffEval (fun c:Int=>(c:K)) z row+
      s*coeffEval (coeffEval (fun c:Int=>(c:K)) z) s p=horner z row+s*bihorner z s p
    rw [coeffEval_horner,ih]

theorem primaryQ_read (z s : K) (i : Fin 4) :
    coeffBiv z s (qCoeffs i)=aaSymQ s z i := by
  rw [coeffBiv_read,←qValues_field s z]
  rfl

theorem primaryBare_read (z s : K) (i : Fin 4) :
    coeffBiv z s (bareCoeffs i)=aaSymBare s z i := by
  rw [coeffBiv_read,←bareValues_field s z]
  rfl

end Table

/-- Exact generic bivariate identity from one literal integer
coefficient Boolean. There is no root sample or degree heuristic. -/
theorem aa_primary_identity_of_literal_coefficients (receipt : primaryCoeffPassed=true)
    (s z : K) :
    cubicBezoutDet (aaSymQ s z) (aaSymBare s z)=
      (aaProjectionFScale:K)*z^4*aaProjectionF s z := by
  letI : Arithmetic BivCoeff := bivArith
  letI : Arithmetic K := ringArith K
  let g := coeffBivMap z s
  have e := coeffBivMap_zero z s primaryDifference receipt
  change g.f (primaryDet qCoeffs bareCoeffs ⊖ numR 48*primaryZ4*primaryFCoeffs)=0 at e
  rw [g.sub,g.mul,g.mul,g.num,primaryDet_map] at e
  have q : (fun i=>g.f (qCoeffs i))=aaSymQ s z := funext (primaryQ_read z s)
  have p : (fun i=>g.f (bareCoeffs i))=aaSymBare s z := funext (primaryBare_read z s)
  rw [q,p,primaryDet_ring] at e
  rw [show g.f primaryZ4=z^4 from primaryZ4_read z s,
    show g.f primaryFCoeffs=aaProjectionF s z from primaryF_read z s] at e
  apply sub_eq_zero.mp
  simpa only [subR,sub_eq_add_neg,aaProjectionFScale,numR,Int.cast_ofNat,
    Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_ofNat] using e

theorem actual_AA_primary_horizon_of_literal_coefficients (receipt : primaryCoeffPassed=true)
    {z u v : K} (point : AAAlgebraicPoint z u v) : aaProjectionF (u+v) z=0 :=
  aa_w_projection_zero_of_identity point (aa_primary_identity_of_literal_coefficients receipt)

open scoped Matrix

theorem actual_guarded_AA_primary_of_literal_coefficients {A : Matrix (Fin 8) (Fin 8) K}
    {b : Fin 8→K} {γ : K} (receipt : primaryCoeffPassed=true)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (vis : weightedSeed A b≠0) (hb : ∀ i,b i≠0)
    (hf : frontNearTap γ A≠0) (hr : rearNearTap γ A b≠0)
    (f1 : seed γ⁻¹ A 1≠0) (f2 : seed γ⁻¹ A 2≠0) (r6 : seed γ⁻¹ A 6≠0) (r5 : seed γ⁻¹ A 5≠0)
    (u1 : frontFirstGap γ A≠1) (u2 : frontFirstGap γ A≠2)
    (v1 : rearFirstGap γ A≠1) (v2 : rearFirstGap γ A≠2) :
    aaProjectionF (frontFirstGap γ A+rearFirstGap γ A) γ⁻¹=0 := by
  obtain ⟨point,_⟩ := actual_AA_coefficient_rows ho ha hd hγ vis hb hf hr
    f1 f2 r6 r5 u1 u2 v1 v2
  exact actual_AA_primary_horizon_of_literal_coefficients receipt point

#print axioms aa_primary_identity_of_literal_coefficients
#print axioms actual_AA_primary_horizon_of_literal_coefficients
#print axioms actual_guarded_AA_primary_of_literal_coefficients

end
end RKResearch.Certified.MixedResidue.AAFour
end
