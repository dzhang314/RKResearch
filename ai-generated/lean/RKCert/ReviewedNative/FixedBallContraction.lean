module
public import RKCert.ReviewedNative.FixedBallSecant

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant
open scoped BigOperators Matrix
open Expr

variable {n : ℕ}

def fixedBox (c : Fin n→ℚ) (r : ℚ) : Fin n→FixedBall :=
  fun i=>FixedBall.enclose (uniformBox c r i)

def fixedRowMag (c : Fin n→ℚ) (r : ℚ) (g : Expr n) : ℚ :=
  let J := fixedJet (fixedBox c r) g
  ∑ j : Fin n, J.slopes[j.val].mag

/-- A centre correction bound calculated by the same fixed-point arithmetic. -/
def fixedCorrection (c : Fin n→ℚ) (g : Expr n) (i : Fin n) : ℚ :=
  let J := fixedJet (fixedBox c 0) g
  (J.value.add (FixedBall.point (-(c i)))).mag

theorem fixedCorrection_sound (c : Fin n→ℚ) (g : Expr n) (i : Fin n) :
    |eval c g-c i|≤fixedCorrection c g i := by
  let x : Fin n→ℝ := fun k=>(c k:ℝ)
  have hx : ∀ k,(fixedBox c 0 k).toBall.Contains (x k) := by
    intro k
    apply FixedBall.enclose_sound
    simp [uniformBox,Ball.Contains,x]
  have h1 := fixedValue_sound (fixedBox c 0) x hx g
  have h2 := FixedBall.point_sound (-(c i))
  have hh := Ball.abs_le_mag (FixedBall.add_sound h1 h2)
  change |eval x g+((-(c i):ℚ):ℝ)|≤(fixedCorrection c g i:ℝ) at hh
  rw [←eval_cast_rat, Rat.cast_neg, ←sub_eq_add_neg, ←Rat.cast_sub, ←Rat.cast_abs] at hh
  exact_mod_cast hh

theorem fixedEval_lipschitz (g : Fin n→Expr n) (c : Fin n→ℚ) (r q : ℚ)
    (hq : 0≤q) (hb : ∀ i, fixedRowMag c r (g i)≤q)
    (x y : Fin n→ℝ) (hx : ∀ i,(uniformBox c r i).Contains (x i))
    (hy : ∀ i,(uniformBox c r i).Contains (y i)) :
    dist (evalMap g x) (evalMap g y) ≤ (q:ℝ)*dist x y := by
  have hx' : ∀ i,(fixedBox c r i).toBall.Contains (x i) :=
    fun i=>FixedBall.enclose_sound (hx i)
  have hy' : ∀ i,(fixedBox c r i).toBall.Contains (y i) :=
    fun i=>FixedBall.enclose_sound (hy i)
  rw [dist_eq_norm,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ)≤_)]
  intro i
  simp only [Pi.sub_apply,Real.norm_eq_abs,evalMap,secant_identity]
  let J := fixedJet (fixedBox c r) (g i)
  calc
    |∑ j, secant x y (g i) j * (x j-y j)| ≤
        ∑ j, |secant x y (g i) j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, (J.slopes[j.val].mag:ℝ)*‖x-y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have h1 := Ball.abs_le_mag (fixedSecant_sound (fixedBox c r) x y hx' hy' (g i) j)
      have h2 : |x j-y j|≤‖x-y‖ := by
        simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) j
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = (fixedRowMag c r (g i):ℝ)*‖x-y‖ := by
      simp only [fixedRowMag,J,Rat.cast_sum,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb i) (norm_nonneg _)

theorem exists_root_of_fixedBall (F : Fin n→Expr n) (Q P : Matrix (Fin n) (Fin n) ℚ)
    (hinv : P*Q=1) (c : Fin n→ℚ) (r q d : ℚ)
    (hr : 0≤r) (hq : 0≤q) (hq1 : q<1) (hd : 0≤d)
    (hbudget : d+q*r≤r)
    (hcenter : ∀ i, fixedCorrection c (newton F Q i) i≤d)
    (hb : ∀ i, fixedRowMag c r (newton F Q i)≤q) :
    ∃ x : Fin n→ℝ, (∀ i,(uniformBox c r i).Contains (x i)) ∧ evalMap F x=0 := by
  obtain ⟨x,hx,h⟩ := exists_fixedPoint_of_lip (newton F Q) c r q d hr hq hq1 hd hbudget
    (fun i=>(fixedCorrection_sound c (newton F Q i) i).trans (hcenter i))
    (fixedEval_lipschitz (newton F Q) c r q hq hb)
  exact ⟨x,hx,newton_fixed_is_root F Q P hinv x h⟩

end RKResearch.Certified.RationalBallSecant
