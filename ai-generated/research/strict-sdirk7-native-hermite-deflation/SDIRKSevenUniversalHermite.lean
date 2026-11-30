module
public import SDIRKSevenScalarCrossContacts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Universal quadratic-contact decomposition of the SDIRK7 crossing P

Rescaling coefficients absorbs all but two powers of the horizon. The
identity is checked for arbitrary coefficient vectors, before either
arithmetic profile is substituted. -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def scaleProfile {n : ℕ} (z : K) (h : Fin n → K) : Fin n → K :=
  fun i => h i*z^i.val

lemma betaCross_scaleProfile {m n : ℕ} (z : K) (h : Fin m → K) (k : Fin n → K) (j : ℕ) :
    betaCross z h k j=betaCross 1 (scaleProfile z h) (scaleProfile z k) j := by
  unfold betaCross scaleProfile
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [one_pow,one_mul,pow_add]
  ring

def scaledAdvance (z : K) (h : Fin 3 → K) : Fin 4 → K :=
  ![-h 0,z*h 0-h 1,z*h 1/2-h 2,z*h 2/3]

lemma scaleProfile_advance (z : K) (h : Fin 3 → K) :
    scaleProfile z (causalAdvance h)=scaledAdvance z (scaleProfile z h) := by
  funext i
  fin_cases i <;> norm_num [scaleProfile,causalAdvance,scaledAdvance] <;> ring

def scaledQ (z : K) (h k : Fin 3 → K) : K :=
  betaCross 1 (scaledAdvance z h) (scaledAdvance z k) 0

def scaledP (z : K) (h k : Fin 3 → K) : K :=
  let t := betaCross 1 h (scaledAdvance z k) 0
  let l := betaCross 1 h (scaledAdvance z k) 1
  let m := betaCross 1 (scaledAdvance z h) k 1
  betaCross 1 h k 2*t^2-(l+m)*betaCross 1 h k 1*t+l*m*betaCross 1 h k 0

lemma causalQ_scaleProfile (z : K) (h k : Fin 3 → K) :
    causalQ z h k=scaledQ z (scaleProfile z h) (scaleProfile z k) := by
  simp only [causalQ,scaledQ,betaCross_scaleProfile z,scaleProfile_advance]

lemma causalP_scaleProfile (z : K) (h k : Fin 3 → K) :
    causalP z h k=scaledP z (scaleProfile z h) (scaleProfile z k) := by
  simp only [causalP,causalT,causalL,causalM,scaledP,betaCross_scaleProfile z,scaleProfile_advance]

/-- The six quadratic monomials, in a fixed order used by the Hermite lift. -/
def squareFeatures (h : Fin 3 → K) : Fin 6 → K :=
  ![h 0^2,h 0*h 1,h 0*h 2,h 1^2,h 1*h 2,h 2^2]

/-- The symmetric quadratic-on-each-bank lift on already scaled profiles. -/
def hermiteQuotient (h k : Fin 3 → K) : K :=
  let x := squareFeatures h
  let y := squareFeatures k
  ((2100*x 0+2100*x 1+1540*x 2+350*x 3+420*x 4+105*x 5)*y 0+
   (2100*x 0+1960*x 1+1400*x 2+280*x 3+315*x 4+70*x 5)*y 1+
   (1540*x 0+1400*x 1+1010*x 2+175*x 3+190*x 4+38*x 5)*y 2+
   (350*x 0+280*x 1+175*x 2+35*x 3+35*x 4+7*x 5)*y 3+
   (420*x 0+315*x 1+190*x 2+35*x 3+33*x 4+6*x 5)*y 4+
   (105*x 0+70*x 1+38*x 2+7*x 3+6*x 4+x 5)*y 5)/25200

/-- The four cubic forms vanishing on the full Hermite strip after
an arithmetic profile is substituted. The last is the edge discriminant. -/
def cubicFeatures (h : Fin 3 → K) : Fin 4 → K :=
  ![h 0^2*h 1,h 0^2*h 2,h 0*h 1*h 2,h 2*(h 1^2-4*h 0*h 2)]

def hermiteGram (x y : Fin 4 → K) : K :=
  (6300*x 0+12600*x 1+1260*x 2+105*x 3)*y 0+
  (12600*x 0+24480*x 1+2340*x 2+180*x 3)*y 1+
  (1260*x 0+2340*x 1+210*x 2+15*x 3)*y 2+
  (105*x 0+180*x 1+15*x 2+x 3)*y 3

omit [CharZero K] in
theorem hermiteGram_smul (a b : K) (x y : Fin 4 → K) :
    hermiteGram (a • x) (b • y)=a*b*hermiteGram x y := by
  unfold hermiteGram
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
/-- A single universal rational identity simultaneously encodes the two
Hermite contact strips, without parameter-dependent denominators. -/
theorem scaled_universal_hermite (z : K) (h k : Fin 3 → K) :
    scaledP z h k=scaledQ z h k*hermiteQuotient h k-
      z^2*hermiteGram (cubicFeatures h) (cubicFeatures k)/54432000 := by
  norm_num [scaledP,scaledQ,scaledAdvance,betaCross,hermiteQuotient,squareFeatures,
    hermiteGram,cubicFeatures,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.factorial]
  ring

theorem universal_hermite (z : K) (h k : Fin 3 → K) :
    causalP z h k=causalQ z h k*hermiteQuotient (scaleProfile z h) (scaleProfile z k)-
      z^2*hermiteGram (cubicFeatures (scaleProfile z h))
        (cubicFeatures (scaleProfile z k))/54432000 := by
  rw [causalP_scaleProfile,causalQ_scaleProfile]
  exact scaled_universal_hermite z (scaleProfile z h) (scaleProfile z k)

#print axioms scaled_universal_hermite
#print axioms universal_hermite

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
