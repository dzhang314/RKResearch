module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare

open scoped BigOperators

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- Literal clock differences from two specified terminal sites. -/
def terminalNumerator (X J : ι→K) (s t i : ι) : K :=
  (X t-X i)*J s+(X i-X s)*J t

/-- Head interpolation before any elimination or division. -/
def headNumerator (X W phi R : ι→K) (h k i : ι) : K :=
  (X k-X i)*W h*phi h*R k+(X i-X h)*W k*phi k*R h

def squareGate (X D W phi R : ι→K) (h k : ι) : K :=
  ∑ i : ι, R i^2*(headNumerator X W phi R h k i)^2*
    ∏ j ∈ Finset.univ.erase i,D j*W j

/-- Exact denominator-free square gate. The scalar equalities are the
cardinal relation for actual weights, the affine numerator for an
adjoint with five vanishing moments, and the full paid weighted advance
in its two-dimensional adjoint span. No pivots, distinctness, positivity,
or nonzero D/W/carrier coefficients are required here. -/
theorem squareGate_eq_zero (X D W b phi r : ι→K) (h k s t : ι)
    (q₀ q₁ a₀ a₁ : K)
    (cardinal : ∀ i,W i=D i*b i)
    (affine : ∀ i,D i*r i=q₀+q₁*X i)
    (span : ∀ i,b i*phi i=r i*(a₀+a₁*X i))
    (paid : ∑ i : ι,b i*phi i^2=0) :
    squareGate X D W phi (terminalNumerator X (fun i=>D i*r i) s t) h k=0 := by
  let R := terminalNumerator X (fun i=>D i*r i) s t
  let F (i : ι) := a₀+a₁*X i
  let Δ := X t-X s
  let G := (X k-X h)*R h*R k
  let M := headNumerator X W phi R h k
  have tr (i) : R i=Δ*(D i*r i) := by
    change (X t-X i)*(D s*r s)+(X i-X s)*(D t*r t)=(X t-X s)*(D i*r i)
    rw [affine,affine,affine]
    ring
  have hd (i) : Δ*(W i*phi i)=R i*F i := by
    rw [tr i,cardinal]
    calc
      _ = Δ*D i*(b i*phi i) := by ring
      _ = _ := by rw [span i]; dsimp [F]; ring
  have mid (i) : Δ*M i=G*F i := by
    calc
      _ = (X k-X i)*(Δ*(W h*phi h))*R k+
          (X i-X h)*(Δ*(W k*phi k))*R h := by dsimp [M,headNumerator]; ring
      _ = _ := by rw [hd h,hd k]; dsimp [G,F]; ring
  have read (i) : R i*M i=G*(D i*b i*phi i) := by
    calc
      _ = D i*r i*(Δ*M i) := by rw [tr]; ring
      _ = D i*r i*(G*F i) := by rw [mid]
      _ = G*D i*(r i*F i) := by ring
      _ = _ := by rw [show r i*F i=b i*phi i from (span i).symm]; ring
  have term (i : ι) :
      R i^2*(M i)^2*(∏ j ∈ Finset.univ.erase i,D j*W j)=
        (G^2*(∏ j : ι, D j*W j))*(b i*phi i^2) := by
    calc
      _ = (R i*M i)^2*(∏ j ∈ Finset.univ.erase i,D j*W j) := by ring
      _ = (G*(D i*b i*phi i))^2*(∏ j ∈ Finset.univ.erase i,D j*W j) := by rw [read]
      _ = (G^2*((∏ j ∈ Finset.univ.erase i,D j*W j)*(D i*W i)))*(b i*phi i^2) := by
        rw [cardinal i]
        ring
      _ = _ := by rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  change (∑ i : ι,R i^2*(M i)^2*∏ j ∈ Finset.univ.erase i,D j*W j)=0
  simp_rw [term]
  rw [←Finset.mul_sum,paid,mul_zero]

#print axioms squareGate_eq_zero
end RKResearch.Certified.Graded.SDIRKSeven.FractionFreeSquare
end
