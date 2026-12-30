module
public import RKCert.ReviewedNative.PolynomialTreeReplay
public import RKResearch.ERK
public import RKCert.NearOrder.ExactSpineThirteenReviewed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import all Init.Data.List.Basic
import all Init.Data.Array.Basic
import all Init.Data.Vector.Basic

@[expose] public section
namespace RKResearch.Certified.ConfluentFive
open RKResearch FiniteRootedTree IntegerPolyRootReplay PolynomialTreeReplay
open scoped Matrix BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def d : ZP := [-720, -1920, 9180, 44460, 65040, 33120, -8640, -21840, -10080, 2880, 1920]
def e : ZP := [0, -216, -324, -192, -36, 72, 24]
def M : Fin 5→Fin 5→ZP := !![[],[],[],[],[];
[-192, -416, 2704, 10632, 11416, 160, -6720, -4672, 224, 2112, 128, -256],[],[],[],[];
[-72, -156, 1014, 3987, 4281, 60, -2520, -1752, 84, 792, 48, -96],[-216, -468, 3042, 11961, 12843, 180, -7560, -5256, 252, 2376, 144, -288],[],[],[];
[-720, -75, 7035, 22695, 37485, 40440, 33600, 22320, 11940, 4920, 960],[2700, -225, -25875, -76275, -138825, -174600, -151200, -90000, -33300, -5400],[-2700, -900, 28500, 87900, 142200, 150600, 109200, 54000, 16800, 2400],[],[];
[-720, -6015, -24105, -65670, -131700, -187500, -186180, -129960, -60240, -16800, -1920],[2700, 24075, 103725, 295650, 591300, 801900, 720900, 430200, 154800, 21600],[-2700, -20700, -78600, -222900, -480300, -674400, -560400, -271200, -76800, -9600],[0, 720, 8160, 37380, 85740, 93120, 17040, -50880, -27840, 7680, 3840],[]]
def w : Fin 5→ZP := ![[0, -27, -27, -6, 12, 16, 4],[],[0, -125, -125],[-6, -47, -135, -160, -40, 48, 16],[6, -17, -37, -26, -8, 8, 4]]

def target (t : FiniteRootedTree) : ZP :=
  if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=120 then [12,12]
  else if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=30 then [12,-3]
  else [12]

theorem checked : checkP M w d e target 12 5=true := by decide +kernel

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem stageScale (x : K) : eval d x =
    60*(x-2)^2*(x+1)*(2*x+1)^3*(2*x^2+2*x+3)*(2*x^2+4*x-1) := by
  unfold d
  simp only [eval,Int.cast_ofNat,Int.cast_neg, mul_zero,add_zero]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weightScale (x : K) : eval e x =
    12*x*(x-2)*(x+1)*(x+3)*(2*x^2+2*x+3) := by
  unfold e
  simp only [eval,Int.cast_ofNat,Int.cast_neg,mul_zero,add_zero]
  ring

theorem nonzero_scales (x : K) (hx : 0<x) (hsmall : x<1/10) :
    eval d x≠0 ∧ eval e x≠0 := by
  have h1 : x-2≠0 := by linarith
  have h2 : x+1≠0 := by linarith
  have h3 : 2*x+1≠0 := by linarith
  have h4 : 2*x^2+2*x+3≠0 := by nlinarith [sq_nonneg x]
  have h5 : 2*x^2+4*x-1≠0 := by
    have : x*x < (1/10:K)*(1/10) := mul_lt_mul hsmall hsmall.le hx (by norm_num)
    nlinarith
  have h6 : x+3≠0 := by linarith
  rw [stageScale,weightScale]
  exact ⟨by positivity, by positivity⟩

noncomputable def A (x : K) : Matrix (Fin 5) (Fin 5) K :=
  (eval d x)⁻¹ • matrixAt M x
noncomputable def b (x : K) : Fin 5→K :=
  (eval e x)⁻¹ • vectorAt w x

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem explicit (x : K) : ERK (A x) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [A,matrixAt,M,eval]

theorem exact_conditions (x : K) (hx : 0<x) (hsmall : x<1/10)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤5) :
    ((t.factorial:ℕ):K)*(b x ⬝ᵥ Φ t (A x)) =
    if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=120 then 1+x
    else if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=30 then 1-x/4 else 1 := by
  obtain ⟨hd,he⟩ := nonzero_scales x hx hsmall
  have hp := checkP_sound M w d e target 12 5 checked x t ht
  let r : K := if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=120 then 1+x
    else if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=30 then 1-x/4 else 1
  have htarg : eval (target t) x=12*r := by
    unfold target r
    split_ifs <;> simp only [eval,Int.cast_ofNat,Int.cast_neg,mul_zero,add_zero] <;> ring
  have hp' : ((t.factorial:ℕ):K)*(vectorAt w x ⬝ᵥ Φ t (matrixAt M x)) =
      r*eval e x*(eval d x)^((t.order:ℕ)-1) := by
    rw [htarg] at hp
    linear_combination (1/12:K)*hp
  change ((t.factorial:ℕ):K)*(b x ⬝ᵥ Φ t (A x))=r
  have hA : matrixAt M x=eval d x • A x := by
    unfold A
    rw [smul_smul,mul_inv_cancel₀ hd,one_smul]
  have hb : vectorAt w x=eval e x • b x := by
    unfold b
    rw [smul_smul,mul_inv_cancel₀ he,one_smul]
  rw [hA,hb,Φ_matrix_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hp'
  have hreg : IsLeftRegular (eval e x*(eval d x)^((t.order:ℕ)-1)) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero he (pow_ne_zero _ hd))).isRegular.left
  apply hreg
  change (eval e x*(eval d x)^((t.order:ℕ)-1))*(((t.factorial:ℕ):K)*(b x ⬝ᵥ Φ t (A x))) =
    (eval e x*(eval d x)^((t.order:ℕ)-1))*r
  linear_combination hp'

theorem order_four (x : K) (hx : 0<x) (hsmall : x<1/10) :
    HasOrder 4 (A x) (b x) := by
  intro t ht
  have h := exact_conditions x hx hsmall t (by omega)
  have hn : (t.order:ℕ)≠5 := by omega
  simpa [hn] using h

/-- The last output coefficient grows like -1/(36 x). -/
theorem last_weight_formula (x : K) (hx : 0<x) (hsmall : x<1/10) :
    b x 4=(2*x^2+4*x-1)/(12*x*(x+3)) := by
  have he := (nonzero_scales x hx hsmall).2
  have h3 : x+3≠0 := by linarith
  have h2 : x-2≠0 := by linarith
  have h1 : x+1≠0 := by linarith
  have hq : 2*x^2+2*x+3≠0 := by nlinarith [sq_nonneg x]
  change (eval e x)⁻¹*eval (w 4) x=_
  have hw : w 4=[6,-17,-37,-26,-8,8,4] := by decide +kernel
  rw [weightScale,hw]
  simp only [eval,Int.cast_ofNat,Int.cast_neg,mul_zero,add_zero]
  field_simp [ne_of_gt hx,h1,h2,h3,hq]
  ring

/-- A quantitative divergence bound along the explicit family. -/
theorem last_weight_growth (x : K) (hx : 0<x) (hsmall : x<1/10) :
    1/72 ≤ x*|b x 4| := by
  rw [last_weight_formula x hx hsmall]
  have hp : 0<12*x*(x+3) := by positivity
  have hsq : x*x<(1/10:K)*(1/10) := mul_lt_mul hsmall hsmall.le hx (by norm_num)
  have hn : 2*x^2+4*x-1<0 := by nlinarith
  rw [abs_div,abs_of_neg hn,abs_of_pos hp]
  have hq : 0<12*(x+3) := by positivity
  calc
    (1:K)/72 ≤ -(2*x^2+4*x-1)/(12*(x+3)) :=
      (le_div_iff₀ hq).2 (by nlinarith)
    _ = _ := by field_simp [ne_of_gt hx,ne_of_gt (by linarith : 0<x+3)]
/-- Five-stage ERK order four can approach every order-five equation
arbitrarily closely even though no five-stage order-five tableau exists. -/
theorem arbitrary_small_defect (δ : K) (hδ : 0<δ) :
    ∃ A : Matrix (Fin 5) (Fin 5) K, ∃ b : Fin 5→K,
      ERK A ∧ HasOrder 4 A b ∧
      ∀ t : FiniteRootedTree, (t.order:ℕ)≤5 →
        |((t.factorial:ℕ):K)*(b ⬝ᵥ Φ t A)-1|<δ := by
  let x := min (δ/2) (1/20)
  have hx : 0<x := by dsimp [x]; exact lt_min (by linarith) (by norm_num)
  have hsmall : x<1/10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδx : x<δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨A x,b x,explicit x,order_four x hx hsmall,?_⟩
  intro t ht
  rw [exact_conditions x hx hsmall t ht]
  split_ifs <;> rw [abs_lt] <;> constructor <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unattained : ¬ ∃ A : Matrix (Fin 5) (Fin 5) K, ∃ b : Fin 5→K,
    ERK A ∧ HasOrder 5 A b := by
  rintro ⟨A,b,ha,h⟩
  have h' := ERK.thirteenSpine_stage_bound ha (h.hasThirteenSpineOrder (by decide : 5≤5))
    (by decide : 5≤5)
  omega

#print axioms checked
#print axioms exact_conditions
#print axioms last_weight_growth
#print axioms arbitrary_small_defect
#print axioms unattained
end RKResearch.Certified.ConfluentFive
