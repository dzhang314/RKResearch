module
public import SDIRKSevenSingularFixedActual
public import SDIRKSevenSingularFixedLeaf
public import SDIRKSevenSimpleGhostActualCompiled
public import SDIRKSevenSimpleGhostLeaf

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch RKResearch.Certified.MixedResidue.AAFour
open scoped Matrix

variable {K : Type} [Field K] [CharZero K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

theorem no_actual_singular_rear_fixed_stride
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b0 : b 0=0) (ku : arithmeticKappa (frontFirstGap γ A)=0)
    (rg : RearTapGuard γ A b true)
    (stride : rearFirstGap γ A=1 ∨ rearFirstGap γ A=2) : False :=
  no_actual_singular_rear_fixed_stride_of_replays
    ⟨fixedSingularCheckedZ1,fixedSingularCheckedZ2,fixedSingularCheckedA1,fixedSingularCheckedA2⟩
    ho ha hd hγ b0 ku rg stride

theorem actual_singular_rear_nonexceptional
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (b0 : b 0=0) (ku : arithmeticKappa (frontFirstGap γ A)=0) :
    rearFirstGap γ A≠1 ∧ rearFirstGap γ A≠2 :=
  actual_singular_rear_nonexceptional_of_replays
    ⟨fixedSingularCheckedZ1,fixedSingularCheckedZ2,fixedSingularCheckedA1,fixedSingularCheckedA2⟩
    ⟨simpleGhostAZ,simpleGhostZG,simpleGhostAG⟩ ho ha hd hγ b0 ku

#print axioms no_actual_singular_rear_fixed_stride
#print axioms actual_singular_rear_nonexceptional

end RKResearch.Certified.Graded.SDIRKSeven.Border
end
