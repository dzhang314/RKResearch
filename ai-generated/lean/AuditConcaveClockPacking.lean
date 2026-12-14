module

public import RKCert.ReviewedNative.ConcaveClockPacking
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace RKResearch.Certified.Graded

open RKResearch Polynomial RKResearch.Certified.FiniteLanePacking
open RKCert.ReviewedNative.FiniteGaussianNodalLift RKCert.ReviewedNative.UnitBetaSquareMass

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A : Matrix ι ι K} {b : ι → K} {N J p : ℕ}

/-- Typed orientation check: one affine target correction handles
all negative-clock columns without bounding their number. -/
noncomputable def auditAffineMask
    (hb : ∀ i, 0 ≤ b i) (sign : ∀ i j, 0 ≤ A i j * nodes A j) :
    ConcaveClockMask A b Finset.univ 0 1 where
  W := 1
  D := X
  a := 1
  f := 0
  g := 0
  Wd := by simp
  Dd := by simp
  shape := by simp
  ha := zero_le_one
  hf := le_rfl
  hg := le_rfl
  live := Or.inl zero_lt_one
  initial := fun i => by simpa only [eval_one, mul_one] using hb i
  initial_off := fun i hi => (hi (Finset.mem_univ i)).elim
  initial_mass := by
    simpa [weighted_apply, intervalFactor, betaWeight] using (mass_beta_pos (K := K) 1 1)
  links := fun i _ j => by simpa only [eval_X] using sign i j
  cut := fun _ _ j hj => (hj (Finset.mem_univ j)).elim

example (ho : HasOrder p A b) (hb : ∀ i, 0 ≤ b i) (sign : ∀ i j, 0 ≤ A i j * nodes A j)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : 8*N+3 ≤ p) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ Fintype.card ι := by
  simpa only [Finset.card_univ] using
    concave_clock_count (N := N) (J := J) ho (auditAffineMask hb sign) big groups (by omega)

example (ho : HasOrder 4099 A b) (hb : ∀ i, 0 ≤ b i) (sign : ∀ i j, 0 ≤ A i j * nodes A j) :
    6324256 ≤ Fintype.card ι := by
  have h := concave_clock_count (N := 512) (J := 3) ho
    (auditAffineMask hb sign) (by norm_num) (by norm_num) (by norm_num)
  simpa only [Finset.card_univ] using (show 6324256 ≤ (Finset.univ : Finset ι).card from h)

example {d : ℕ} {l r x : K}
    (w : ThreeBetaIntervalWitness d l r) (h0 : 0 < x) (h1 : x < 1) :
    ∃ Q : K[X], Q.natDegree ≤ d ∧
      0 < weighted mass ((X*(1-X) : K[X]).comp (C x*X)) (intervalFactor l r * Q^2) := by
  simpa using concave_comp_witness (a := 0) (b := 0) (c := 1)
    w h0 h1 le_rfl le_rfl zero_le_one (Or.inr (Or.inr zero_lt_one))

-- Preserve the typed unsigned theorem independently of the new path.
example (ho : HasOrder p A b) (hb : ∀ i, 0 ≤ b i) (hA : ∀ i j, 0 ≤ A i j)
    (big : 512 ≤ N) (groups : 8^J ≤ N) (pay : 6*N ≤ p) :
    (2*N+1-N/2)*((J+1)*(N/64))*(N/2+1) ≤ Fintype.card ι :=
  nonnegative_clock_count_six ho hb hA big groups pay

#check nonnegative_clock_count_of_witnesses
#check nonnegative_clock_count
#check nonnegative_clock_count_six
#print axioms concave_clock_count

end RKResearch.Certified.Graded
