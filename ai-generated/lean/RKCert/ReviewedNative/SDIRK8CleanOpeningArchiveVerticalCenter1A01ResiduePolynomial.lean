module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1TensorFactor
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Two small explicit Euclidean steps at the literal center-one
cubic; independent of the actual A01 calculation or valuation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open VerticalCenter1Model (centerOneCubic)

variable {R : Type*} [CommRing R]

def centerOneA01ResidueValue (x : R) : R := 898+926*x+558*x^2

variable [IsDomain R]

theorem center_one_A01_residue_nonzero (x : R) (hp : (1031:R)=0)
    (root : centerOneCubic (559:R) x=0) : centerOneA01ResidueValue x≠0 := by
  let P:=x^3+30*x^2+900*x+904
  let Q:=x^2+604*x+9
  have u₄₃₉ : IsUnit (439:R) := by
    refine isUnit_iff_exists_inv.mpr ⟨876,?_⟩
    linear_combination (373:R)*hp
  have hc : centerOneCubic (559:R) x=(439:R)*P := by
    unfold centerOneCubic P
    linear_combination ((-325:R)-780*x+570*x^2+x^3)*hp
  have p : P=0 :=
    (mul_eq_zero.mp (hc.symm.trans root)).resolve_left u₄₃₉.ne_zero
  have u₅₅₈ : IsUnit (558:R) := by
    refine isUnit_iff_exists_inv.mpr ⟨279,?_⟩
    linear_combination (151:R)*hp
  have hq : centerOneA01ResidueValue x=(558:R)*Q := by
    unfold centerOneA01ResidueValue Q
    linear_combination ((-4:R)-326*x)*hp
  intro dead
  have q : Q=0 :=
    (mul_eq_zero.mp (hq.symm.trans dead)).resolve_left u₅₅₈.ne_zero
  have hrem : P-(x+457)*Q=140*x-116 := by
    unfold P Q
    linear_combination ((-3:R)-267*x-x^2)*hp
  have lin : (140:R)*x-116=0 := by
    rw [←hrem,p,q,mul_zero,sub_zero]
  have bad : (178:R)=0 := by
    unfold Q at q
    linear_combination (19600:R)*q-(140*x+84676)*lin-(9698:R)*hp
  have endUnit : IsUnit (178:R) := by
    refine isUnit_iff_exists_inv.mpr ⟨446,?_⟩
    linear_combination (77:R)*hp
  exact endUnit.ne_zero bad

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
