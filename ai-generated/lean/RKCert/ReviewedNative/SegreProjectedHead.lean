module

public import RKCert.ReviewedNative.PolynomialRankOneConstantColumns
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Signed projected-head reduction for two adjacent cofactors.
Only the shared side column is read to the first surviving order.
The polynomial and local-ring coefficient reads remain separate. -/
namespace RKResearch.Certified.SegreProjectedHead
open SmallProjectiveCubicCut Polynomial
open PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def headCoeff (p : Segre.Col R[X]) (n : ℕ) : Segre.Col R :=
  ⟨p.a.coeff n,p.b.coeff n,p.c.coeff n⟩

theorem column_shift_of_dvd (p : Segre.Col R[X]) (n : ℕ)
    (h₀ : (X:R[X])^n∣p.a) (h₁ : (X:R[X])^n∣p.b) (h₂ : (X:R[X])^n∣p.c) :
    ∃ q : Segre.Col R[X],p=scale ((X:R[X])^n) q := by
  obtain ⟨a,ha⟩:=h₀
  obtain ⟨b,hb⟩:=h₁
  obtain ⟨c,hc⟩:=h₂
  rcases p with ⟨p₀,p₁,p₂⟩
  change p₀=(X:R[X])^n*a at ha
  change p₁=(X:R[X])^n*b at hb
  change p₂=(X:R[X])^n*c at hc
  refine ⟨⟨a,b,c⟩,?_⟩
  change (⟨p₀,p₁,p₂⟩:Segre.Col R[X])=
    ⟨(X:R[X])^n*a,(X:R[X])^n*b,(X:R[X])^n*c⟩
  rw [ha,hb,hc]

private theorem middle_scale (s : R) (c p d : Segre.Col R) :
    Segre.det c (scale s p) d=s*Segre.det c p d := by
  simp only [Segre.det,scale]
  ring

private theorem middle_combine (r s : R) (c p d : Segre.Col R) :
    Segre.det c (add (scale r p) (scale s d)) d=r*Segre.det c p d := by
  simp only [Segre.det,add,scale]
  ring

private theorem coeff_shift (n : ℕ) (f : R[X]) :
    (((X:R[X])^n)*f).coeff n=f.coeff 0 := by
  simpa only [Nat.zero_add] using coeff_X_pow_mul f n 0

theorem determinant_middle_head (n : ℕ) (c M d : Segre.Col R[X])
    (factor : ∃ q : Segre.Col R[X],M=scale ((X:R[X])^n) q) :
    (Segre.det c M d).coeff n=Segre.det (headCoeff c 0) (headCoeff M n) (headCoeff d 0) := by
  obtain ⟨q,hq⟩:=factor
  have hc : headCoeff (scale ((X:R[X])^n) q) n=headCoeff q 0 := by
    simp only [headCoeff,scale,coeff_shift]
  calc
    _=(Segre.det c (scale ((X:R[X])^n) q) d).coeff n := by rw [hq]
    _=(((X:R[X])^n)*Segre.det c q d).coeff n := by rw [middle_scale]
    _=(Segre.det c q d).coeff 0 := coeff_shift n _
    _=_ := by
      rw [hq,hc]
      simp only [Segre.det,headCoeff,coeff_add,coeff_sub,mul_coeff_zero]

/-- Use the same read at n=1 for the first diagonal variation
and at n=3 for the centered reciprocal candidate. -/
theorem signed_cofactors_of_projected_head (n : ℕ) (r s : R) (c₀ c₁ c₂ c₃ : Segre.Col R[X])
    (factor : ∃ q : Segre.Col R[X],
      add (scale (C r) c₂) (scale (C s) c₃)=scale ((X:R[X])^n) q) :
    let L:=add (scale (C r) c₂) (scale (C s) c₃)
    r*(Segre.det c₁ c₂ c₃).coeff n=
      Segre.det (headCoeff c₁ 0) (headCoeff L n) (headCoeff c₃ 0) ∧
    r*(-Segre.det c₀ c₂ c₃).coeff n=
      -Segre.det (headCoeff c₀ 0) (headCoeff L n) (headCoeff c₃ 0) := by
  let L:=add (scale (C r) c₂) (scale (C s) c₃)
  have hf : ∃ q : Segre.Col R[X],L=scale ((X:R[X])^n) q := factor
  have read (c : Segre.Col R[X]) : r*(Segre.det c c₂ c₃).coeff n=
      Segre.det (headCoeff c 0) (headCoeff L n) (headCoeff c₃ 0) := calc
    _=(C r*Segre.det c c₂ c₃).coeff n := (coeff_C_mul _).symm
    _=(Segre.det c L c₃).coeff n := by
      change _=(Segre.det c (add (scale (C r) c₂) (scale (C s) c₃)) c₃).coeff n
      rw [middle_combine]
    _=_ := determinant_middle_head n c L c₃ hf
  exact ⟨read c₁,by rw [coeff_neg,mul_neg,read c₀]⟩

private theorem projected_pluecker (c₀ c₁ c₃ p q : Segre.Col R) :
    Segre.det c₁ p c₃*(-Segre.det c₀ q c₃)-
        (-Segre.det c₀ p c₃)*Segre.det c₁ q c₃=
      Segre.det c₀ c₁ c₃*Segre.det p q c₃ := by
  simp only [Segre.det]
  ring

/-- Both heads use the same unknown diagonal correction t.
Eliminate it with the signed actual gate. The only cancellation
is the supplied nonzero centered cofactor r. -/
theorem actual_head_two_projected_columns [IsDomain R]
    (r s h₀ h₁ a₀ a₁ e₀ e₁ t : R) (c₀ c₁ c₃ p q : Segre.Col R)
    (rLive : r≠0) (rRead : r=Segre.det c₀ c₁ c₃) (gate : h₀*s=h₁*r)
    (read₀ : h₀=e₀+t*a₀) (read₁ : h₁=e₁+t*a₁)
    (aRead₀ : r*a₀=Segre.det c₁ p c₃) (aRead₁ : r*a₁= -Segre.det c₀ p c₃)
    (eRead₀ : r*e₀=Segre.det c₁ q c₃) (eRead₁ : r*e₁= -Segre.det c₀ q c₃) :
    (a₀*s-a₁*r)*h₀=Segre.det p q c₃ := by
  have elim : (a₀*s-a₁*r)*h₀=r*(a₀*e₁-a₁*e₀) := by
    linear_combination a₀*gate+r*(a₀*read₁-a₁*read₀)
  apply mul_left_cancel₀ rLive
  rw [elim]
  calc
    _=(r*a₀)*(r*e₁)-(r*a₁)*(r*e₀) := by ring
    _=_ := by rw [aRead₀,aRead₁,eRead₀,eRead₁,projected_pluecker,←rRead]

end RKResearch.Certified.SegreProjectedHead
