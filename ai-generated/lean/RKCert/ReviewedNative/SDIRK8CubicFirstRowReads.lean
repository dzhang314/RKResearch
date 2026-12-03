module

public import RKCert.ReviewedNative.SDIRK8FirstClockDeparture
public import RKCert.ReviewedNative.NonsingularEightCubicDefectRank

@[expose] public section
namespace RKResearch.Certified.Graded.CubicReads
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}

abbrev D2 (A : Matrix (Fin s) (Fin s) K) := monomialStageDefect A 1
abbrev D3 (A : Matrix (Fin s) (Fin s) K) := monomialStageDefect A 2
def firstQuadratic (g x : K) := 2*(g*x+(x-g)*g)-x^2
def firstCubic (g x : K) := 3*(g*x^2+(x-g)*g^2)-x^3

theorem quadratic_column : D2 A=(2:K) • mat A (nodes A)-(nodes A)^2 := by
  ext i
  change ((1+1:ℕ):K)*(A *ᵥ (nodes A)^1) i-(nodes A i)^(1+1)=_
  simp only [pow_one,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
  rfl

theorem cubic_column : D3 A=(3:K) • mat A ((nodes A)^2)-(nodes A)^3 := by
  ext i
  rfl

theorem first_quadratic (low : A.IsLowerTriangular) (g : K) (hd : ∀ i,A i i=g) (i : Fin s)
    (prev : ∀ (j : Fin s), (j < i) → nodes A j=g) : D2 A i=firstQuadratic g (nodes A i) := by
  rw [quadratic_column]
  change 2*mat A (nodes A) i-(nodes A i)^2=_
  rw [const_predecessor_read low g hd i _ g prev]
  rfl

theorem first_cubic (low : A.IsLowerTriangular) (g : K) (hd : ∀ i,A i i=g) (i : Fin s)
    (prev : ∀ (j : Fin s), (j < i) → nodes A j=g) : D3 A i=firstCubic g (nodes A i) := by
  rw [cubic_column]
  change 3*mat A ((nodes A)^2) i-(nodes A i)^3=_
  rw [const_predecessor_read low g hd i _ (g^2) (fun j hj=>by simp [Pi.pow_apply,prev j hj])]
  rfl

theorem earlier_defect (low : A.IsLowerTriangular) (g : K) (hd : ∀ i,A i i=g) (i : Fin s)
    (prev : ∀ (j : Fin s), (j < i) → nodes A j=g) : ∀ (j : Fin s), (j < i) → D2 A j=g^2 := by
  intro j hj
  rw [first_quadratic low g hd j (fun k hk=>prev k (hk.trans hj)),prev j hj]
  unfold firstQuadratic
  ring

theorem first_shift (low : A.IsLowerTriangular) (g : K) (hd : ∀ i,A i i=g) (i : Fin s)
    (prev : ∀ (j : Fin s), (j < i) → nodes A j=g) :
    (mat A (D2 A)-g • D2 A) i=(nodes A i-g)*g^2 := by
  change mat A (D2 A) i-g*D2 A i=_
  rw [const_predecessor_read low g hd i _ _ (earlier_defect low g hd i prev)]
  ring

theorem first_difference (low : A.IsLowerTriangular) (g : K) (hd : ∀ i,A i i=g) (i : Fin s)
    (prev : ∀ (j : Fin s), (j < i) → nodes A j=g) :
    (D3 A-mat A (D2 A)-diag (nodes A) (D2 A)) i=0 := by
  change D3 A i-mat A (D2 A) i-nodes A i*D2 A i=0
  rw [const_predecessor_read low g hd i _ _ (earlier_defect low g hd i prev),
    first_cubic low g hd i prev,first_quadratic low g hd i prev]
  unfold firstCubic firstQuadratic
  ring

end RKResearch.Certified.Graded.CubicReads
