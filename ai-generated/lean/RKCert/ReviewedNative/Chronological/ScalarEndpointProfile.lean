module

public import RKCert.ReviewedNative.Chronological.AnchoredScalarCofactorExit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

/-! # Scalar-exit hypotheses from a polynomial final profile

A literal endpoint detector pulls rank one back from the terminal
profile. Two independent affine coordinates certify primitivity
without a separate polynomial gcd calculation. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

/-- Two distinct coordinates with independent affine coefficients
give an explicit polynomial Bézout read of the whole profile. -/
theorem polynomial_profile_bezout_of_affine_pair
    {K ι : Type*} [Field K] [Fintype ι] (p : ι → K[X]) (i j : ι)
    (a b c d : K) (pi : p i = C a+C b*X) (pj : p j = C c+C d*X)
    (independent : a*d-b*c ≠ 0) :
    ∃ u : ι → K[X], ∑ k, u k*p k = 1 := by
  classical
  let Δ := a*d-b*c
  let x : ι → K[X] := Pi.single i (C d)
  let y : ι → K[X] := Pi.single j (C b)
  refine ⟨fun k => C Δ⁻¹*(x k-y k),?_⟩
  have row (k : ι) (r : K) : ∑ l, (Pi.single k (C r) : ι → K[X]) l*p l = C r*p k := by
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro l _ hl
      rw [Pi.single_eq_of_ne hl,zero_mul]
    · simp
  have collapse : C d*p i-C b*p j=C Δ := by
    rw [pi,pj,show Δ=a*d-b*c from rfl,map_sub,map_mul,map_mul]
    ring
  calc
    _ = C Δ⁻¹*((∑ k, x k*p k)-(∑ k, y k*p k)) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    _ = 1 := by
      rw [show (∑ k, x k*p k)=C d*p i from row i d,
        show (∑ k, y k*p k)=C b*p j from row j b,collapse,← C_mul,
        inv_mul_cancel₀ independent,map_one]

/-- A nonzero scalar final image and injectivity of the read on
the relevant kernel give a normalized generator of the entire
kernel. Intermediate states need not themselves be polynomial. -/
theorem normalized_kernel_line_of_final_profile
    {K ι β : Type*} [Field K] (E : Submodule (RatFunc K) (β → RatFunc K))
    (f : ι → β) (p : ι → K[X]) (j : ι) (p0 : p j ≠ 0)
    (visible : Set.InjOn (fun (w : β → RatFunc K) i => w (f i)) E)
    (profile : ∀ w ∈ E, ∃ s : RatFunc K,
      ∀ i, w (f i) = s * algebraMap K[X] (RatFunc K) (p i))
    (live : ∃ w ∈ E, w (f j) ≠ 0) :
    ∃ v ∈ E,
      (∀ w ∈ E, ∃ a : RatFunc K, w = a • v) ∧
      ∀ i, v (f i) = algebraMap K[X] (RatFunc K) (p i) /
        algebraMap K[X] (RatFunc K) (p j) := by
  let σ := algebraMap K[X] (RatFunc K)
  have j0 : σ (p j) ≠ 0 := RatFunc.algebraMap_ne_zero p0
  obtain ⟨w,hw,w0⟩ := live
  obtain ⟨s,hs⟩ := profile w hw
  have b0 : w (f j) ≠ 0 := w0
  let v := (w (f j))⁻¹ • w
  have hv : v ∈ E := E.smul_mem _ hw
  have ratio (i : ι) : v (f i) = σ (p i)/σ (p j) := by
    change (w (f j))⁻¹*w (f i) = _
    have s0 : s ≠ 0 := by
      intro z
      exact b0 (by rw [hs,z,zero_mul])
    have w_eq (i) : w (f i) = s*σ (p i) := hs i
    rw [w_eq j,w_eq i]
    field_simp [s0,j0]
  refine ⟨v,hv,?_,ratio⟩
  intro y hy
  obtain ⟨s',hs'⟩ := profile y hy
  let a := s'*σ (p j)
  refine ⟨a,visible hy (E.smul_mem a hv) ?_⟩
  funext i
  change y (f i) = a*v (f i)
  have y_eq : y (f i) = s' * σ (p i) := hs' i
  rw [y_eq,ratio]
  dsimp only [a]
  field_simp [j0]

end RKResearch.Certified.Graded.Chronological
