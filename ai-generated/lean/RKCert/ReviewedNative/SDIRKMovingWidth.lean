module

public import RKCert.ReviewedNative.SDIRKMovingExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # An integer width estimate with the moving-depth coefficient -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open scoped Matrix

/-- Once the live older cohorts pay copies, the new high marks and
preparation account exactly for the excess over the linear intake. -/
theorem movingIncrement_late {m : ℕ} (loans : 113≤m+1) :
    movingIncrement m = (m+1)+2*movingDepth (m+1)+movingPrep m+8 := by
  let n := m+1
  let L := movingDepth n
  let prep := movingPrep m
  have depthBudget : 14*L≤n := movingDepth_linearBudget (by omega)
  have prepCap : prep≤2*(L+1) := by
    change (if L=movingDepth m then 0 else 2*(L+1)) ≤ 2*(L+1)
    split <;> omega
  have mark : movingMarks n=2*L+6 := by
    rw [movingMarks,ite_eq_right (show n≠99 by omega)]
  have nonneg : movingMarks n+prep≤n := by omega
  have demand : movingCopyDemand n prep=n-(movingMarks n+prep) := by
    rw [movingCopyDemand,ite_eq_right (show ¬n<113 by omega)]
  change (prep+(n+3-movingCopyDemand n prep-prep))+m = n+2*L+prep+8
  rw [demand,mark]
  omega

private theorem increment_le {m : ℕ} (started : 99≤m) :
    movingIncrement m ≤ (m+1)+2*movingDepth (m+1)+movingPrep m+120 := by
  by_cases early : m+1<113
  · rw [movingIncrement_early started early]
    omega
  · rw [movingIncrement_late (by omega)]
    omega

private def squareMass (d : ℕ) : ℕ := d*(d+1)*(2*d+1)

private def prepMass (d : ℕ) : ℕ := d*(d+3)

private theorem prepMass_step (m : ℕ) :
    prepMass (movingDepth (m+1)) = prepMass (movingDepth m)+movingPrep m := by
  let d := movingDepth m
  let L := movingDepth (m+1)
  change prepMass L = prepMass d + (if L=d then 0 else 2*(L+1))
  by_cases equal : L=d
  · rw [ite_eq_left equal,equal,Nat.add_zero]
  · have lo : d≤L := movingDepth_mono (Nat.le_succ _)
    have hi : L≤d+1 := movingDepth_succ_le m
    have rise : L=d+1 := by omega
    rw [ite_eq_right equal,rise]
    unfold prepMass
    ring

/-- The square mass pays for a depth increase exactly when its new
square has been paid by the current index. This avoids any explicit
summation of square roots, including during the capped ramp. -/
private theorem squareMass_step (m : ℕ) :
    12*movingDepth m*(m+1)+12*movingDepth (m+1)+4*squareMass (movingDepth (m+1))
      ≤ 12*movingDepth (m+1)*(m+2)+4*squareMass (movingDepth m) := by
  let d := movingDepth m
  let L := movingDepth (m+1)
  change 12*d*(m+1)+12*L+4*squareMass L ≤ 12*L*(m+2)+4*squareMass d
  by_cases equal : L=d
  · rw [equal]
    nlinarith
  · have lo : d≤L := movingDepth_mono (Nat.le_succ _)
    have hi : L≤d+1 := movingDepth_succ_le m
    have rise : L=d+1 := by omega
    have square : 2*(L*L)≤m+1 := movingDepth_sq (m+1)
    rw [rise] at square ⊢
    unfold squareMass
    nlinarith only [square]

private theorem movingWidth_mass (j : ℕ) :
    let m := 99+j
    let d := movingDepth m
    6*movingWidth j+4*squareMass d ≤
      3*m*(m+1)+12*d*(m+1)+6*prepMass d+720*m := by
  induction j with
  | zero => decide
  | succ j ih =>
    let m := 99+j
    let d := movingDepth m
    let L := movingDepth (m+1)
    change 6*(movingWidth j+movingIncrement m)+4*squareMass L ≤
      3*(m+1)*(m+2)+12*L*(m+2)+6*prepMass L+720*(m+1)
    have old : 6*movingWidth j+4*squareMass d ≤
        3*m*(m+1)+12*d*(m+1)+6*prepMass d+720*m := ih
    have width := increment_le (m:=m) (by dsimp [m]; omega)
    have square := squareMass_step m
    have prep := prepMass_step m
    change movingIncrement m ≤ (m+1)+2*L+movingPrep m+120 at width
    change 12*d*(m+1)+12*L+4*squareMass L ≤ 12*L*(m+2)+4*squareMass d at square
    change prepMass L = prepMass d+movingPrep m at prep
    nlinarith only [old,width,square,prep]

/-- Beyond the fixed ramp the square-root depth is maximal. A
constant allowance handles the smaller startup depths in one bound. -/
private theorem movingDepth_remainder (m : ℕ) :
    m≤2*(movingDepth m*movingDepth m)+4*movingDepth m+106 := by
  by_cases grown : 106≤m
  · have cap := Nat.lt_succ_sqrt (m/2)
    rw [← movingDepth_eq_sqrt grown] at cap
    change m/2 < (movingDepth m+1)*(movingDepth m+1) at cap
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at cap
    omega
  · omega

private theorem movingWidth_reduced (j : ℕ) :
    let m := 99+j
    let d := movingDepth m
    6*movingWidth j ≤ 3*m*(m+1)+8*d*m+950*m := by
  let m := 99+j
  let d := movingDepth m
  change 6*movingWidth j ≤ 3*m*(m+1)+8*d*m+950*m
  have full : 6*movingWidth j+4*squareMass d ≤
      3*m*(m+1)+12*d*(m+1)+6*prepMass d+720*m := movingWidth_mass j
  have sq : 2*(d*d)≤m := movingDepth_sq m
  have remainder : m≤2*(d*d)+4*d+106 := movingDepth_remainder m
  have bound : (4*d)*m ≤ (4*d)*(2*(d*d)+4*d+106) := Nat.mul_le_mul_left _ remainder
  have below : d≤d*d := Nat.le_mul_self d
  unfold squareMass prepMass at full
  nlinarith only [full,sq,bound,below]

/-- An exact integer estimate implying
p²/8 + (1/3)p^(3/2) + O(p) for the constructed all-order width.
The square root is the *floor* natural square root. -/
theorem movingExactWidth_le_scaled (p : ℕ) (positive : 0<p) :
    24*movingExactWidth p ≤ 3*(p*p)+8*(p*Nat.sqrt p)+2400*p := by
  let n := p/2
  by_cases large : 200≤p
  · let j := n-100
    let m := 99+j
    let d := movingDepth m
    have mEq : m=n-1 := by dsimp [m,j,n]; omega
    have cap₀ : 2*m≤p := by dsimp [n] at mEq; omega
    have cap₁ : 2*(m+1)≤p := by dsimp [n] at mEq; omega
    have sq : 2*(d*d)≤m := movingDepth_sq m
    have square : (2*d)*(2*d)≤p := by nlinarith only [sq,cap₀]
    have growth₀ := Nat.mul_le_mul cap₀ cap₁
    have growth₁ := Nat.mul_le_mul cap₀ (Nat.le_sqrt.mpr square)
    have receipt : 6*movingWidth j≤3*m*(m+1)+8*d*m+950*m := movingWidth_reduced j
    rw [movingExactWidth,ite_eq_left large]
    change 24*(movingWidth j+p) ≤ _
    nlinarith only [receipt,cap₀,growth₀,growth₁]
  · have light : movingExactWidth p≤100*p := by
      rw [movingExactWidth,ite_eq_right large]
      by_cases even : p%2=0
      · rw [ite_eq_left even]
        change n^2+p≤100*p
        have small : n≤100 := by dsimp [n]; omega
        have product := Nat.mul_le_mul_right n small
        have cap : 2*n≤p := by dsimp [n]; omega
        nlinarith only [cap,product]
      · rw [ite_eq_right even]
        change (n+1)^2≤100*p
        have small : n+1≤100 := by dsimp [n]; omega
        have cap : n+1≤p := by dsimp [n]; omega
        have product := Nat.mul_le_mul small cap
        nlinarith only [product]
    have bound := Nat.mul_le_mul_left 24 light
    omega

/-- The native finite-field upper with exact ordinary order and a
finite inequality exhibiting both leading coefficients. -/
theorem exists_paidExactMoving_bounded_on_field {K : Type*} [Field K] [Fintype K]
    (p : ℕ) (positive : 0<p) (wide : 5*p<Fintype.card K) (paid : (p.factorial : K) ≠ 0) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s → K),
      24*s≤3*(p*p)+8*(p*Nat.sqrt p)+2400*p ∧
      A.IsLowerTriangular ∧ (∀ i, A i i=1) ∧ HasOrder p A b ∧ ¬HasOrder (p+1) A b := by
  obtain ⟨A,b,lower,diag,order,exactOrder⟩ := exists_paidExactMoving_on_field p positive wide paid
  exact ⟨movingExactWidth p,A,b,movingExactWidth_le_scaled p positive,lower,diag,order,exactOrder⟩

end RKResearch.Certified.SDIRKReusableCohorts
