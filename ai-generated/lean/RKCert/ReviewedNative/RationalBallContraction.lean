module
public import RKCert.ReviewedNative.RationalBallSecant
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Positivity

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant
open scoped BigOperators Matrix
open Set
variable {n : ℕ}

namespace Expr

theorem eval_cast_rat (x : Fin n→ℚ) (f : Expr n) :
    ((eval x f:ℚ):ℝ)=eval (fun i=>(x i:ℝ)) f := by
  induction f with
  | const a => simp [eval]
  | var i => rfl
  | add f g hf hg => simp [eval,Rat.cast_add,hf,hg]
  | neg f hf => simp [eval,Rat.cast_neg,hf]
  | mul f g hf hg => simp [eval,Rat.cast_mul,hf,hg]

/-- Sum expressions without quotienting syntax or imposing formal
commutativity on the expression datatype. -/
def sumExpr (m : ℕ) (f : Fin m→Expr n) : Expr n :=
  match m with
  | 0 => .const 0
  | m+1 => .add (f 0) (sumExpr m (fun i=>f i.succ))

theorem eval_sumExpr {K : Type*} [Field K] [CharZero K] (x : Fin n→K)
    (m : ℕ) (f : Fin m→Expr n) :
    eval x (sumExpr m f)=∑ i,eval x (f i) := by
  induction m with
  | zero => simp [sumExpr,eval]
  | succ m ih => rw [sumExpr,eval,Fin.sum_univ_succ,ih]

def evalMap {K : Type*} [Field K] [CharZero K] (f : Fin n→Expr n) (x : Fin n→K) :
    Fin n→K := fun i=>eval x (f i)

def newton (F : Fin n→Expr n) (Q : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) : Expr n :=
  .add (.var i) (.neg (sumExpr n fun j=>.mul (.const (Q i j)) (F j)))

theorem eval_newton {K : Type*} [Field K] [CharZero K] (F : Fin n→Expr n)
    (Q : Matrix (Fin n) (Fin n) ℚ) (x : Fin n→K) :
    evalMap (newton F Q) x=x-(Q.map (fun q=>(q:K)))*ᵥ(evalMap F x) := by
  ext i
  simp [evalMap,newton,eval,eval_sumExpr,Matrix.mulVec,dotProduct,sub_eq_add_neg]

end Expr

open Expr

def uniformBox (c : Fin n→ℚ) (r : ℚ) : Fin n→Ball :=
  fun i=>⟨c i,r⟩

theorem inUniformBox_iff (c : Fin n→ℚ) (r : ℚ) (hr : 0≤r) (x : Fin n→ℝ) :
    (∀ i,(uniformBox c r i).Contains (x i)) ↔
      x ∈ Metric.closedBall (fun i=>(c i:ℝ)) (r:ℝ) := by
  rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg (by exact_mod_cast hr)]
  simp [uniformBox,Ball.Contains,Real.norm_eq_abs]

/-- Interval bounds on the exact divided-difference rows imply a sup-norm
Lipschitz bound. This proof does not mention derivatives or limits. -/
theorem eval_lipschitz (g : Fin n→Expr n) (box : Fin n→Ball) (q : ℚ)
    (hq : 0≤q)
    (hb : ∀ i, (∑ j, ((jet box (g i)).slope j).mag)≤q)
    (x y : Fin n→ℝ) (hx : ∀ i,(box i).Contains (x i))
    (hy : ∀ i,(box i).Contains (y i)) :
    dist (evalMap g x) (evalMap g y) ≤ (q:ℝ)*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ)≤_)]
  intro i
  simp only [Pi.sub_apply,Real.norm_eq_abs,evalMap,secant_identity]
  calc
    |∑ j, secant x y (g i) j * (x j-y j)| ≤
        ∑ j, |secant x y (g i) j*(x j-y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (((jet box (g i)).slope j).mag:ℝ)*‖x-y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have h1 := Ball.abs_le_mag (secant_sound box x y hx hy (g i) j)
      have h2 : |x j-y j|≤‖x-y‖ := by
        simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) j
      exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = ((∑ j, ((jet box (g i)).slope j).mag:ℚ):ℝ)*‖x-y‖ := by
      rw [Rat.cast_sum,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hb i) (norm_nonneg _)

/-- Rational secant certificates produce genuine fixed points in the
closed max-norm box, by the Banach fixed-point theorem. -/
theorem exists_fixedPoint_of_lip (g : Fin n→Expr n) (c : Fin n→ℚ) (r q d : ℚ)
    (hr : 0≤r) (hq : 0≤q) (hq1 : q<1) (hd : 0≤d)
    (hbudget : d+q*r≤r)
    (hcenter : ∀ i, |eval c (g i)-c i|≤d)
    (hLip' : ∀ x y : Fin n→ℝ,
      (∀ i,(uniformBox c r i).Contains (x i)) →
      (∀ i,(uniformBox c r i).Contains (y i)) →
      dist (evalMap g x) (evalMap g y)≤(q:ℝ)*dist x y) :
    ∃ x : Fin n→ℝ, (∀ i,(uniformBox c r i).Contains (x i)) ∧ evalMap g x=x := by
  let cR : Fin n→ℝ := fun i=>(c i:ℝ)
  let s := Metric.closedBall cR (r:ℝ)
  let C : NNReal := ⟨(q:ℝ),by exact_mod_cast hq⟩
  have hc : cR∈s := by
    change dist cR cR≤(r:ℝ)
    rw [dist_self]
    exact_mod_cast hr
  have hdist : dist (evalMap g cR) cR≤(d:ℝ) := by
    rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (by exact_mod_cast hd)]
    intro i
    simp only [Pi.sub_apply,Real.norm_eq_abs,evalMap,cR,←eval_cast_rat]
    exact_mod_cast hcenter i
  have hLip (x y : Fin n→ℝ) (hx : x∈s) (hy : y∈s) :
      dist (evalMap g x) (evalMap g y)≤(q:ℝ)*dist x y :=
    hLip' x y
      ((inUniformBox_iff c r hr x).mpr hx) ((inUniformBox_iff c r hr y).mpr hy)
  have hmaps : MapsTo (evalMap g) s s := by
    intro x hx
    change dist (evalMap g x) cR≤(r:ℝ)
    have hx' : dist x cR≤(r:ℝ) := hx
    calc
      _ ≤ dist (evalMap g x) (evalMap g cR)+dist (evalMap g cR) cR := dist_triangle _ _ _
      _ ≤ (q:ℝ)*dist x cR+(d:ℝ) := add_le_add (hLip x cR hx hc) hdist
      _ ≤ (d:ℝ)+(q:ℝ)*(r:ℝ) := by linarith [mul_le_mul_of_nonneg_left hx' (show (0:ℝ)≤q by exact_mod_cast hq)]
      _ ≤ _ := by exact_mod_cast hbudget
  have hcontract : ContractingWith C (hmaps.restrict (evalMap g) s s) := by
    have hC : (C:ℝ)<1 := by change (q:ℝ)<1; exact_mod_cast hq1
    refine ⟨NNReal.coe_lt_coe.mp hC, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    exact hLip x y x.property y.property
  obtain ⟨x,hx,hfix,-⟩ := hcontract.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps hc (by simp)
  exact ⟨x,(inUniformBox_iff c r hr x).mpr hx,hfix⟩

theorem exists_fixedPoint_of_ball (g : Fin n→Expr n) (c : Fin n→ℚ) (r q d : ℚ)
    (hr : 0≤r) (hq : 0≤q) (hq1 : q<1) (hd : 0≤d)
    (hbudget : d+q*r≤r)
    (hcenter : ∀ i, |eval c (g i)-c i|≤d)
    (hb : ∀ i, (∑ j, ((jet (uniformBox c r) (g i)).slope j).mag)≤q) :
    ∃ x : Fin n→ℝ, (∀ i,(uniformBox c r i).Contains (x i)) ∧ evalMap g x=x :=
  exists_fixedPoint_of_lip g c r q d hr hq hq1 hd hbudget hcenter
    (eval_lipschitz g (uniformBox c r) q hq hb)

/-- The actual residuals vanish if the rational Newton preconditioner
has a left inverse. The preconditioner need not equal the true inverse
of the centre Jacobian. -/
theorem newton_fixed_is_root (F : Fin n→Expr n)
    (Q P : Matrix (Fin n) (Fin n) ℚ) (hinv : P*Q=1)
    (x : Fin n→ℝ) (h : evalMap (newton F Q) x=x) : evalMap F x=0 := by
  rw [eval_newton] at h
  have hz : (Q.map (fun q=>(q:ℝ)))*ᵥ(evalMap F x)=0 := sub_eq_self.mp h
  have hi : (P.map (fun q=>(q:ℝ)))*(Q.map (fun q=>(q:ℝ)))=1 := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ=>M.map (Rat.castHom ℝ)) hinv
    rw [Matrix.map_mul,Matrix.map_one _ (map_zero _) (map_one _)] at hh
    exact hh
  calc
    evalMap F x= (1:Matrix (Fin n) (Fin n) ℝ)*ᵥ(evalMap F x) := by simp
    _ = (P.map (fun q=>(q:ℝ)))*ᵥ((Q.map (fun q=>(q:ℝ)))*ᵥ(evalMap F x)) := by
      rw [Matrix.mulVec_mulVec,hi]
    _=0 := by rw [hz,Matrix.mulVec_zero]

theorem exists_root_of_ball (F : Fin n→Expr n) (Q P : Matrix (Fin n) (Fin n) ℚ)
    (hinv : P*Q=1) (c : Fin n→ℚ) (r q d : ℚ)
    (hr : 0≤r) (hq : 0≤q) (hq1 : q<1) (hd : 0≤d)
    (hbudget : d+q*r≤r)
    (hcenter : ∀ i, |eval c (newton F Q i)-c i|≤d)
    (hb : ∀ i, (∑ j, ((jet (uniformBox c r) (newton F Q i)).slope j).mag)≤q) :
    ∃ x : Fin n→ℝ, (∀ i,(uniformBox c r i).Contains (x i)) ∧ evalMap F x=0 := by
  obtain ⟨x,hx,h⟩ := exists_fixedPoint_of_ball (newton F Q) c r q d hr hq hq1 hd hbudget hcenter hb
  exact ⟨x,hx,newton_fixed_is_root F Q P hinv x h⟩

end RKResearch.Certified.RationalBallSecant
