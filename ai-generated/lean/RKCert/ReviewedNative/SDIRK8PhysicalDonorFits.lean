module

public import RKCert.ReviewedNative.SDIRK8BilateralDonorFit
public import RKCert.ReviewedNative.SDIRK8TrueBilateralDonorGates
public import RKCert.ReviewedNative.SDIRK8PhysicalBlindSource
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open QuadraticPackedRead TwoSiteSquare GradedPathHeight ShiftedWords Bilateral
open CubicReads FrontRead RearRead Phases Square

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

/-- Origins of both fitted arguments are fixed by actual singleton
clocks. This does not identify the two individual donors on either end. -/
theorem frame_options (F : Frame A b g) (c : Case) (z : K) (p : Point c g z)
    (x : val (X c) g z=nodes A F.two) (y : val (Y c) g z=nodes A F.five)
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) {B : K}
    (S : Scale A g B) : (B=0 ∨ B=val (survivor c false) g z) ∧
      ((¬∀ i,b i*D2 A i=0) → upperBeta F=0 ∨ upperBeta F=val (survivor c true) g z) := by
  have f3 : 3*(nodes A F.two-g)/2=nodes A F.three-g:=by
    apply (div_eq_iff (by norm_num : (2:K)≠0)).mpr
    linear_combination -F.ordinary
  have f4 : 3*(1-g-nodes A F.five)/2=1-g-nodes A F.four:=by
    apply (div_eq_iff (by norm_num : (2:K)≠0)).mpr
    linear_combination -(F.reflected o w lo nz hd)
  constructor
  · apply actual_options c false g z _ _ _ p x y
    change gate (Fjet (scalar g) g (nodes A F.five)) g B (nodes A F.two-g) (3*(nodes A F.two-g)/2)=0
    rw [f3]
    simpa only [CubicReads.shift,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
      using paid_front_gate F o w lo nz hd short S
  · intro seen
    apply actual_options c true g z _ _ _ p x y
    change gate (Rjet (scalar g) g (nodes A F.two)) g (upperBeta F) (1-g-nodes A F.five)
      (3*(1-g-nodes A F.five)/2)=0
    rw [f4]
    exact paid_reverse_gate F o w lo nz hd seen

/-- Original coordinates, original output weights and original donor
laws. No sign, output-support, or separate clock assumption is made. -/
def Openings (A : Matrix (Fin (s+1)) (Fin (s+1)) K) (b : Fin (s+1)→K) (g : K) : Prop:=
  ∃ (F : Frame A b g) (c : Case) (z B : K), Point c g z ∧
    val (X c) g z=nodes A F.two ∧ val (Y c) g z=nodes A F.five ∧ Scale A g B ∧
    val (survivor c false) g z≠0 ∧ val (survivor c true) g z≠0 ∧
    ((∀ i,b i*D2 A i=0) → B=0 ∧ upperBeta F≠0 ∧
      D2 A=g^2 • Pi.single F.z (1:K) ∧ b F.z=0) ∧
    ((¬∀ i,b i*D2 A i=0) → B=val (survivor c false) g z ∧
      (upperBeta F=0 ∨ upperBeta F=val (survivor c true) g z)) ∧
    (upperBeta F=0 → b F.z=0)

theorem physical_donor_specialization (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) : Openings A b g := by
  obtain ⟨F,phase⟩:=physical_middle_phase o w lo g nz hd short
  obtain ⟨B,S⟩:=scale_exists o w lo nz hd
  have pt : ∃ (c : Case) (z : K),Point c g z ∧ val (X c) g z=nodes A F.two ∧ val (Y c) g z=nodes A F.five:=by
    rcases phase with ⟨h,m⟩|⟨h,m⟩
    · exact ⟨.seven,nodes A F.two,seven_point h m⟩
    · exact ⟨.twentyEight,0,twenty_eight_point h m⟩
  obtain ⟨c,z,p,x,y⟩:=pt
  have opts:=frame_options F c z p x y o w lo nz hd short S
  have one:=before_top_only o w lo nz hd F.D (cover_full o w lo nz hd F.D) F.sink F.at6.left.2
  refine ⟨F,c,z,B,p,x,y,S,(both_fits c false g z p).distinct,(both_fits c true g z p).distinct,?_,?_,?_⟩
  · intro off
    have v:=original_source_only F o w lo nz hd short off
    exact ⟨blind_scale_zero F o w lo nz hd short off S,blind_signed_scale_live F o w lo nz hd short off one,v.1,v.2.1⟩
  · intro seen
    have ne : B≠0:=by
      rintro rfl
      exact seen ((blind_iff_zero_scale F o w lo nz hd short).2 S)
    exact ⟨opts.1.resolve_left ne,opts.2 seen⟩
  · exact signed_zero_forces_source_silent F o w lo nz hd short one

/-- Real-first dichotomy: a path with eight genuine strict taps is
not addressed by the five-site donor specialization and is retained verbatim. -/
theorem real_donor_or_eight {A : Matrix (Fin (s+1)) (Fin (s+1)) ℝ} {b : Fin (s+1)→ℝ}
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular)
    (g : ℝ) (nz : g≠0) (hd : ∀ i,A i i=g) :
    (∃ i,Steps (edgeMatrix A g) b 8 i) ∨ Openings A b g := by
  by_cases h : ∃ i,Steps (edgeMatrix A g) b 8 i
  · exact Or.inl h
  · exact Or.inr (physical_donor_specialization o w lo g nz hd (fun i p=>h ⟨i,p⟩))

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
