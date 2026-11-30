module
public import SDIRKSevenSingularLinearSound
public import SDIRKSevenSingularLinearLeaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}
local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic K := ringArith K
local instance : Arithmetic GhostV := ghostVArith
local instance (R : Type*) [Arithmetic R] : Arithmetic (List R) := listArith R

theorem actual_singular_linear_gap_contact
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (front : Bool) (fg : FrontTapGuard γ A front) (rg : RearTapGuard γ A b true)
    (ku : arithmeticKappa (frontFirstGap γ A)=0) :
    let f := ghostVRead (frontFirstGap γ A) ku
    let D := coeffListMap f γ⁻¹
    D.f (singularLinearConst front)+rearFirstGap γ A*D.f (singularLinearLead front)=0 :=
  actual_singular_linear_gap_contact_of_replay ho ha hd hγ front fg rg ku (singularLinearTail_checked front)

#print axioms actual_singular_linear_gap_contact
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
