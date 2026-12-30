module
public import RKCert.ReviewedNative.FixedBallContraction
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant
open Expr
open scoped BigOperators Matrix
variable {n : ℕ}

theorem secant_sumExpr (x y : Fin n→ℝ) (m : ℕ) (f : Fin m→Expr n) (j : Fin n) :
    secant x y (sumExpr m f) j=∑ i,secant x y (f i) j := by
  induction m with
  | zero => simp [sumExpr,secant]
  | succ m ih => rw [sumExpr,secant,Fin.sum_univ_succ,ih]

theorem secant_newton (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ)
    (x y : Fin n→ℝ) (i j : Fin n) :
    secant x y (newton F Q i) j =
      (if i=j then 1 else 0)-∑ k,(Q i k:ℝ)*secant x y (F k) j := by
  simp [newton,secant,secant_sumExpr,eval,sub_eq_add_neg]

/-- The contraction bound itself certifies injectivity of the preconditioner:
I-QJ has norm <1, so the square product QJ is injective, hence surjective.
This avoids computing or storing any rational inverse. -/
theorem fixed_preconditioner_injective (F : Fin n→Expr n)
    (Q : Matrix (Fin n) (Fin n) ℚ) (c : Fin n→ℚ) (r q : ℚ)
    (hr : 0≤r) (hq : 0≤q) (hq1 : q<1)
    (hb : ∀ i,fixedRowMag c r (newton F Q i)≤q) :
    Function.Injective ((Q.map (fun a=>(a:ℝ))).mulVec) := by
  let x : Fin n→ℝ := fun i=>(c i:ℝ)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j=>secant x x (F i) j
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j=>secant x x (newton F Q i) j
  let QR : Matrix (Fin n) (Fin n) ℝ := Q.map (fun a=>(a:ℝ))
  have hs : S=1-QR*J := by
    ext i j
    simp [S,QR,J,secant_newton,Matrix.mul_apply,Matrix.one_apply]
  have hx : ∀ i,(fixedBox c r i).toBall.Contains (x i) := by
    intro i
    apply FixedBall.enclose_sound
    simpa [uniformBox,Ball.Contains,x] using hr
  have hnorm (v : Fin n→ℝ) : ‖S*ᵥv‖≤(q:ℝ)*‖v‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ)≤_)]
    intro i
    simp only [Matrix.mulVec,dotProduct,Real.norm_eq_abs,S,Matrix.of_apply]
    let B := fixedJet (fixedBox c r) (newton F Q i)
    calc
      _ ≤ ∑ j, |secant x x (newton F Q i) j*v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n,(B.slopes[j.val].mag:ℝ)*‖v‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        have h1 := Ball.abs_le_mag (fixedSecant_sound (fixedBox c r) x x hx hx (newton F Q i) j)
        have h2 : |v j|≤‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
        exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = (fixedRowMag c r (newton F Q i):ℝ)*‖v‖ := by
        simp only [fixedRowMag,B,Rat.cast_sum,Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb i) (norm_nonneg _)
  have hker (v : Fin n→ℝ) (hv : (QR*J).mulVec v=0) : v=0 := by
    have hh := hnorm v
    rw [hs,Matrix.sub_mulVec,Matrix.one_mulVec,hv,sub_zero] at hh
    have hq' : (q:ℝ)<1 := by exact_mod_cast hq1
    have hpos : 0≤‖v‖ := norm_nonneg _
    have hz : ‖v‖=0 := by nlinarith
    exact norm_eq_zero.mp hz
  have hinj : Function.Injective (QR*J).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply (LinearMap.ker ((QR*J).mulVecLin)).eq_bot_iff.mpr
    intro v hv
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hv
    exact hker v hv
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  rw [Matrix.mulVecLin_mul] at hsurj
  have hQsurj : Function.Surjective QR.mulVecLin := by
    exact Function.Surjective.of_comp hsurj
  exact LinearMap.injective_iff_surjective.mpr hQsurj

/-- Fully checkable root certificate without an explicit inverse matrix. -/
theorem exists_root_of_fixedBall_no_inverse (F : Fin n→Expr n)
    (Q : Matrix (Fin n) (Fin n) ℚ) (c : Fin n→ℚ) (r q d : ℚ)
    (hr : 0≤r) (hq : 0≤q) (hq1 : q<1) (hd : 0≤d)
    (hbudget : d+q*r≤r)
    (hcenter : ∀ i,fixedCorrection c (newton F Q i) i≤d)
    (hb : ∀ i,fixedRowMag c r (newton F Q i)≤q) :
    ∃ x : Fin n→ℝ, (∀ i,(uniformBox c r i).Contains (x i)) ∧ evalMap F x=0 := by
  obtain ⟨x,hx,h⟩ := exists_fixedPoint_of_lip (newton F Q) c r q d hr hq hq1 hd hbudget
    (fun i=>(fixedCorrection_sound c (newton F Q i) i).trans (hcenter i))
    (fixedEval_lipschitz (newton F Q) c r q hq hb)
  rw [eval_newton] at h
  have hz := sub_eq_self.mp h
  have hj := fixed_preconditioner_injective F Q c r q hr hq hq1 hb
  exact ⟨x,hx,hj (by simpa using hz)⟩

end RKResearch.Certified.RationalBallSecant
