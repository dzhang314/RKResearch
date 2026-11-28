module

public import RKCert.ReviewedNative.ERK10Q3TowerFlagReplay
public import RKCert.ReviewedNative.ERK10Q3TowerReceipts
public import RKCert.ReviewedNative.ERK10Q3TowerRootExistence
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace RKResearch.Certified.ERK10Q3Tower
open RKResearch ERK10Q3TowerFlagReplay ERK10Q3TowerData CubicQuadraticQuadraticReplay
open scoped Matrix

theorem exact_literal_order10 {K : Type*} [Field K] [CharZero K] {x y z : K}
    (h : Roots packet.red x y z) :
    ERK (A packet x y z) ∧ HasOrder 10 (A packet x y z) (b packet x y z) ∧
    ¬ HasOrder 11 (A packet x y z) (b packet x y z) :=
  ⟨strict packet x y z,order_ten h receipts,no_order_eleven h receipts⟩

theorem exists_literal_exact_order10 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ x y z : K, Roots packet.red x y z ∧
      ERK (A packet x y z) ∧ HasOrder 10 (A packet x y z) (b packet x y z) ∧
      ¬ HasOrder 11 (A packet x y z) (b packet x y z) := by
  obtain ⟨x,y,z,h⟩ := roots_in_algClosed (K:=K) packet.red
  exact ⟨x,y,z,h,exact_literal_order10 h⟩

theorem exists_exact15_order10_algebraic :
    ∃ (a : Matrix (Fin 15) (Fin 15) (AlgebraicClosure ℚ)) (v : Fin 15 → AlgebraicClosure ℚ),
      ERK a ∧ HasOrder 10 a v ∧ ¬ HasOrder 11 a v := by
  obtain ⟨x,y,z,_,h⟩ := exists_literal_exact_order10 (K:=AlgebraicClosure ℚ)
  exact ⟨A packet x y z,b packet x y z,h⟩

end RKResearch.Certified.ERK10Q3Tower

#print axioms RKResearch.Certified.ERK10Q3Tower.exact_literal_order10
#print axioms RKResearch.Certified.ERK10Q3Tower.exists_exact15_order10_algebraic
