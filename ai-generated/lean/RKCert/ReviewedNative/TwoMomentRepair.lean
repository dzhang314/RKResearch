module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.TwoMomentRepair
open scoped BigOperators
variable {I K : Type*} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Compress any signed correction to the two extreme clocks without
increasing its absolute coefficient sum. -/
theorem moment_bound (c d : I→K) (L U r₀ r₁ : K)
    (hL : ∀ i,L≤c i) (hU : ∀ i,c i≤U)
    (h₀ : ∑ i,d i=r₀) (h₁ : ∑ i,c i*d i=r₁) :
    |U*r₀-r₁|+|r₁-L*r₀| ≤ (U-L)*∑ i,|d i| := by
  classical
  have ha : U*r₀-r₁=∑ i,(U-c i)*d i := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h₀,h₁]
  have hb : r₁-L*r₀=∑ i,(c i-L)*d i := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h₀,h₁]
  rw [ha,hb]
  calc
    |∑ i,(U-c i)*d i|+|∑ i,(c i-L)*d i| ≤
        (∑ i,|(U-c i)*d i|)+(∑ i,|(c i-L)*d i|) :=
      add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = (U-L)*∑ i,|d i| := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hU i)),
        abs_of_nonneg (sub_nonneg.mpr (hL i))]
      ring

def left (L U r₀ r₁ : K) : K := (U*r₀-r₁)/(U-L)
def right (L U r₀ r₁ : K) : K := (r₁-L*r₀)/(U-L)

omit [IsStrictOrderedRing K] in
theorem two_moments (L U r₀ r₁ : K) (h : L<U) :
    left L U r₀ r₁+right L U r₀ r₁=r₀ ∧
      L*left L U r₀ r₁+U*right L U r₀ r₁=r₁ := by
  have hn : U-L≠0 := sub_ne_zero.mpr h.ne'
  constructor
  · simp only [left,right,← add_div]
    apply (div_eq_iff hn).mpr
    ring
  · simp only [left,right,← mul_div_assoc,← add_div]
    apply (div_eq_iff hn).mpr
    ring

theorem optimal_norm (c d : I→K) (L U r₀ r₁ : K) (h : L<U)
    (hL : ∀ i,L≤c i) (hU : ∀ i,c i≤U)
    (h₀ : ∑ i,d i=r₀) (h₁ : ∑ i,c i*d i=r₁) :
    |left L U r₀ r₁|+|right L U r₀ r₁| ≤ ∑ i,|d i| := by
  simp only [left,right,abs_div,abs_of_pos (sub_pos.mpr h),← add_div]
  apply (div_le_iff₀ (sub_pos.mpr h)).mpr
  rw [mul_comm (∑ i,|d i|) (U-L)]
  exact moment_bound c d L U r₀ r₁ hL hU h₀ h₁

/-- The lower bound is attained on two actual extreme-coordinate
indices. No sign or original output-support restriction is imposed. -/
theorem exists_optimal (c : I→K) (L U r₀ r₁ : K) (h : L<U)
    (i j : I) (hi : c i=L) (hj : c j=U) :
    ∃ d : I→K, (∑ k,d k)=r₀ ∧ (∑ k,c k*d k)=r₁ ∧
      (∑ k,|d k|)=|left L U r₀ r₁|+|right L U r₀ r₁| := by
  classical
  have hij : i≠j := by intro he; subst j; exact h.ne (hi.symm.trans hj)
  let d : I→K := fun k=> if k=i then left L U r₀ r₁ else if k=j then right L U r₀ r₁ else 0
  have hdi : d i=left L U r₀ r₁ := by simp [d]
  have hdj : d j=right L U r₀ r₁ := by simp [d,hij.symm]
  have hd0 : ∀ k,k≠i→k≠j→d k=0 := by intro k hk hl; simp [d,hk,hl]
  have hsum (f : I→K) (hf : ∀ k,k≠i→k≠j→f k=0) :
      ∑ k,f k=f i+f j := by
    rw [← Finset.sum_subset (s₁:={i,j}) (Finset.subset_univ _) (by
      intro k _ hk; apply hf k <;> intro he <;> subst k <;> simp at hk)]
    simp [hij]
  refine ⟨d,?_,?_,?_⟩
  · rw [hsum d hd0,hdi,hdj]
    exact (two_moments L U r₀ r₁ h).1
  · rw [hsum (fun k=>c k*d k) (by intro k hk hl; simp [hd0 k hk hl]),hi,hj,hdi,hdj]
    exact (two_moments L U r₀ r₁ h).2
  · rw [hsum (fun k=>|d k|) (by intro k hk hl; simp [hd0 k hk hl]),hdi,hdj]

omit [IsStrictOrderedRing K] in
/-- Exact affine residual evaluation of a two-moment corrected output.
Only the slope of the line through the two chosen stages is divided;
the original output coefficients themselves need not be replaced. -/
theorem affine_repair_identity (c b k : I→K) (L U q₀ q₁ vL vU : K) (h : L<U) :
    q₀*vL+(q₁-L*q₀)*((vU-vL)/(U-L))+
      ∑ i,b i*((k i-vL)-(c i-L)*((vU-vL)/(U-L))) =
      (∑ i,b i*k i)+left L U (q₀-∑ i,b i) (q₁-∑ i,c i*b i)*vL+
        right L U (q₀-∑ i,b i) (q₁-∑ i,c i*b i)*vU := by
  let slope := (vU-vL)/(U-L)
  let r₀ := q₀-∑ i,b i
  let r₁ := q₁-∑ i,c i*b i
  change q₀*vL+(q₁-L*q₀)*slope+(∑ i,b i*((k i-vL)-(c i-L)*slope)) =
    (∑ i,b i*k i)+left L U r₀ r₁*vL+right L U r₀ r₁*vU
  have hsum : (∑ i,b i*((k i-vL)-(c i-L)*slope)) =
      (∑ i,b i*k i)-(∑ i,b i)*vL-((∑ i,c i*b i)-L*(∑ i,b i))*slope := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    congr 1
    simp_rw [← mul_assoc,← Finset.sum_mul]
    congr 1
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    rw [mul_comm (∑ i,b i) L]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hv : vU=vL+(U-L)*slope := by
    dsimp [slope]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr h.ne')]
    ring
  obtain ⟨ha,hb⟩ := two_moments L U r₀ r₁ h
  have hr : r₁-L*r₀=(U-L)*right L U r₀ r₁ := by
    calc
      _ = (L*left L U r₀ r₁+U*right L U r₀ r₁)-L*(left L U r₀ r₁+right L U r₀ r₁) := by rw [ha,hb]
      _ = _ := by ring
  have hrr : r₀*vL=(left L U r₀ r₁+right L U r₀ r₁)*vL := congrArg (fun z=>z*vL) ha.symm
  calc
    _ = (∑ i,b i*k i)+r₀*vL+(r₁-L*r₀)*slope := by
      rw [hsum]; dsimp [r₀,r₁]; ring
    _ = _ := by rw [hrr,hr,hv]; ring

/-- Abstract nearest-rounding certificate for retaining a repaired
coefficient in two words. The nearest-representable competitor is
the original stored coefficient b; the relative error estimates for
both words are separate hypotheses, allowing any precision format. -/
theorem two_word_bound (z b H J u : K) (hu : 0≤u)
    (hnearest : |z-H|≤|z-b|) (hhigh : |z-H|≤u * |z|)
    (hlow : |z-H-J|≤u * |z-H|) :
    |z-(H+J)|≤u*min |z-b| (u*|z|) := by
  rw [show z-(H+J)=z-H-J by ring]
  exact hlow.trans (mul_le_mul_of_nonneg_left (le_min hnearest hhigh) hu)

end RKResearch.Certified.TwoMomentRepair
