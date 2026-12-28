module
public import RKCert.ReviewedNative.Chronological.RationalDenseSchedule
public import RKCert.ReviewedNative.Chronological.DenseAsymptotic

@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift
noncomputable section

theorem rationalDimension_le (n w : ℕ) :
    (rationalDimension n w:ℝ)≤Real.sqrt 2*Real.sqrt ((n+w:ℕ):ℝ)+3 := by
  have h := denseDimension_le (2*n) (2*w)
  have he : ((2*n+2*w:ℕ):ℝ)=2*((n+w:ℕ):ℝ) := by push_cast; ring
  rw [he,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at h
  exact h

theorem rationalDenseLiftCost_potential (h n : ℕ) (hh : 2≤h) (hn : 16*h^4≤n) :
    3*((h:ℝ)-1)*(rationalDenseLiftCost n (denseJump n):ℝ)≤
      2*(Real.sqrt 2*(h:ℝ)+21)*(densePotential n-densePotential (n-denseJump n)) := by
  have hS1 : (1:ℝ)≤Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hS2 : Real.sqrt 2≤2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hc := liftCost_potential_scaled h n (rationalDimension n (denseJump n-1))
    (Real.sqrt 2) hS1 (rationalDimension_le n (denseJump n-1)) hh hn
  change 3*((h:ℝ)-1)*(rationalDenseLiftCost n (denseJump n):ℝ)≤_ at hc
  have hm : densePotential (n-denseJump n)≤densePotential n := densePotential_mono (Nat.sub_le _ _)
  have hcoef : Real.sqrt 2*(h:ℝ)+2*Real.sqrt 2+1+8*(Real.sqrt 2)^2≤Real.sqrt 2*(h:ℝ)+21 := by
    nlinarith only [hS2,hs]
  have he := mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hm)
  linarith only [hc,he]

def rationalDenseTail (h : ℕ) : ℕ := ∑ i ∈ Finset.range (16*h^4), rationalDenseCost i

theorem rationalDenseCost_potential (h : ℕ) (hh : 2≤h) (n : ℕ) :
    3*((h:ℝ)-1)*(rationalDenseCost n:ℝ)≤
      2*(Real.sqrt 2*(h:ℝ)+21)*densePotential n+3*((h:ℝ)-1)*(rationalDenseTail h:ℝ) := by
  have hH : (2:ℝ)≤(h:ℝ) := by exact_mod_cast hh
  have hcoef : 0≤3*((h:ℝ)-1) := by linarith only [hH]
  induction n using Nat.strong_induction_on
  rename_i n ih
  by_cases hs : n<16*h^4
  · have he : rationalDenseCost n≤rationalDenseTail h := by
      unfold rationalDenseTail
      exact Finset.single_le_sum (f:=rationalDenseCost) (fun i _=>Nat.zero_le _) (Finset.mem_range.mpr hs)
    have h1 := mul_le_mul_of_nonneg_left (show (rationalDenseCost n:ℝ)≤(rationalDenseTail h:ℝ) by exact_mod_cast he) hcoef
    have h2 := mul_nonneg (show 0≤2*(Real.sqrt 2*(h:ℝ)+21) by positivity) (densePotential_nonneg n)
    linarith only [h1,h2]
  · have hn : 0<n := by
      have e : 0<16*h^4 := by positivity
      omega
    have hk : n-denseJump n<n := by
      have e := (denseJump_bounds n hn).1
      omega
    have h1 := ih (n-denseJump n) hk
    have h2 := rationalDenseLiftCost_potential h n hh (by omega)
    conv_lhs => rw [rationalDenseCost]
    simp only [show n≠0 by omega,dite_false,Nat.cast_add]
    linarith only [h1,h2]

/-- The endpoint cost inherits the coefficient two from the two half-order
programs, each using the scaled dense circuit. -/
theorem rationalSharpCost_potential (h : ℕ) (hh : 2≤h) (p : ℕ) :
    3*((h:ℝ)-1)*(rationalSharpCost p:ℝ)≤
      (2*(h:ℝ)+42)*densePotential p+
      3*((h:ℝ)-1)*(p:ℝ)+6*((h:ℝ)-1)*(rationalDenseTail h:ℝ) := by
  have H := rationalDenseCost_potential h hh (p/2)
  have J := rationalDenseCost_potential h hh (p-p/2-1)
  have E := mul_le_mul_of_nonneg_left (halfPotential p)
    (show 0≤2*(Real.sqrt 2*(h:ℝ)+21) by positivity)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hD : Real.sqrt 2≤2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have he : (Real.sqrt 2*(h:ℝ)+21)*Real.sqrt 2≤2*(h:ℝ)+42 := by
    have h' := congrArg (fun z : ℝ=>z*(h:ℝ)) hs
    nlinarith only [h',hD]
  have E' := mul_le_mul_of_nonneg_right he (densePotential_nonneg p)
  unfold rationalSharpCost
  push_cast
  nlinarith only [H,J,E,E']

theorem rationalSharpCost_asymptotic (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N, 3*(rationalSharpCost p:ℝ)≤(2+ε)*densePotential p := by
  obtain ⟨h,hh⟩ := exists_nat_gt (max 2 (1+88/ε))
  let H : ℝ := h
  have hH : 2≤H := le_of_lt ((le_max_left _ _).trans_lt hh)
  have hHn : 2≤h := by exact_mod_cast (show (2:ℝ)≤(h:ℝ) from hH)
  have hH1 : 1≤H-1 := by linarith only [hH]
  have hhp : 88≤(H-1)*ε := by
    have he : 1+88/ε≤H := le_of_lt ((le_max_right _ _).trans_lt hh)
    have he' : 88/ε≤H-1 := by linarith only [he]
    exact (div_le_iff₀ hε).mp he'
  have hcoef : (2*H+42)≤(H-1)*(2+ε/2) := by
    nlinarith only [hhp]
  let B : ℝ := rationalDenseTail h
  have hB : 0≤B := by positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (max 1 (max (12/ε) (24*B/ε)))
  let N := r^2
  refine ⟨N,?_⟩
  intro p hp
  let P : ℝ := p
  let T := Real.sqrt P
  have hR : (1:ℝ)≤(r:ℝ) := le_of_lt ((le_max_left _ _).trans_lt hr)
  have hT : (r:ℝ)≤T := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    change (r:ℝ)^2≤(p:ℝ)
    exact_mod_cast hp
  have hT1 : 1≤T := hR.trans hT
  have hP1 : 1≤P := by
    have he : 1≤T^2 := by nlinarith only [hT1,sq_nonneg (T-1)]
    simpa [T,Real.sq_sqrt (show 0≤P by positivity)] using he
  have hTε : 12≤ε*T := by
    have he : 12/ε≤T := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_of_lt hr))).trans hT
    have := (div_le_iff₀ hε).mp he
    linarith only [this]
  have hTεB : 24*B≤ε*T := by
    have he : 24*B/ε≤T := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_of_lt hr))).trans hT
    have := (div_le_iff₀ hε).mp he
    linarith only [this]
  have hP : 0≤P := by positivity
  have hT0 : 0≤T := by linarith only [hT1]
  have hC0 := rationalSharpCost_potential h hHn p
  change 3*(H-1)*(rationalSharpCost p:ℝ)≤(2*H+42)*(P*T)+3*(H-1)*P+6*(H-1)*B at hC0
  have g1 := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hP hT0)
  have g2 := mul_le_mul_of_nonneg_right hTε (mul_nonneg (show 0≤H-1 by linarith only [hH]) hP)
  have g3 := mul_le_mul_of_nonneg_right hTεB (show 0≤H-1 by linarith only [hH])
  have g4 := mul_le_mul_of_nonneg_right hP1 (mul_nonneg (show 0≤H-1 by linarith only [hH]) (mul_nonneg hε.le hT0))
  have G : (H-1)*(3*(rationalSharpCost p:ℝ))≤(H-1)*((2+ε)*(P*T)) := by
    nlinarith only [hC0,g1,g2,g3,g4]
  exact le_of_mul_le_mul_left G (by linarith only [hH])

/-- Rational coefficients attain leading upper coefficient 2/3. The same
bound holds over every characteristic-zero field. -/
theorem rational_upper_two_thirds {F : Type*} [Field F] [CharZero F] (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N, ∃ s : ℕ,
      3*(s:ℝ)≤(2+ε)*densePotential p ∧
      ∃ A : Matrix (Fin s) (Fin s) F, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b := by
  obtain ⟨N,hN⟩ := rationalSharpCost_asymptotic ε hε
  exact ⟨N,fun p hp=>⟨rationalSharpCost p,hN p hp,exists_erk_rationalSharpCost_charZero p⟩⟩

end
end RKResearch.Certified.Graded.DenseLift
