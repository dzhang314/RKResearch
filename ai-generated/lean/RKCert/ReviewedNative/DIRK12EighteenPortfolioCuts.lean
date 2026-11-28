module

public import RKCert.ReviewedNative.DIRK12RationalEighteenFlag
public import RKCert.ReviewedNative.DIRK12RationalEighteenCompanionFlag
public import RKCert.ReviewedNative.ERKIdempotentScalarCut
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact order lifts across complementary scalar projectors. The two
order-thirteen defect numerators need only generate the unit ideal. -/
namespace RKResearch.Certified.DIRK12EighteenPortfolio
open RKResearch FiniteRootedTree ScaledIntegerFlagReplay ERKIdempotentScalarCut
open scoped Matrix
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

local notation "D₀" => DIRK12RationalEighteenFlag.D
local notation "D₁" => DIRK12RationalEighteenCompanionFlag.D
local notation "P₀" => DIRK12RationalEighteenFlag.packet
local notation "P₁" => DIRK12RationalEighteenCompanionFlag.packet

def WidthEighteen (R : Type*) [CommRing R] : Prop :=
  ∃ (A : Matrix (Fin 18) (Fin 18) R) (b : Fin 18 → R),
    A.IsLowerTriangular ∧ A 0 0 = 0 ∧ (60:R)*A 1 1 = 1 ∧
      HasOrder 12 A b ∧ ¬ HasOrder 13 A b

variable {R : Type*} [CommRing R]

private theorem complement {e : R} (he : e*e=e) : (1-e)*(1-e)=1-e := by
  calc
    _ = 1-2*e+e*e := by ring
    _ = _ := by rw [he]; ring

private theorem orthogonal {e : R} (he : e*e=e) : e*(1-e)=0 := by
  rw [mul_sub,mul_one,he,sub_self]

private theorem cut_sum {e : R} (he : e*e=e) {U V : Matrix (Fin 18) (Fin 18) R}
    {u v : Fin 18→R} (hV : e•V=0) (hv : e•v=0) (hu : e•u=u)
    (t : FiniteRootedTree) : e*cond (U+V) (u+v) t=cond U u t := by
  have hA : e•(U+V)=e•U := by rw [smul_add,hV,add_zero]
  have hb : e•(u+v)=e•u := by rw [smul_add,hv,add_zero]
  exact (cut_condition he hA hb t).trans (cut_condition_self hu t)

private theorem branch_order (P : Packet 18) (hc : Receipts 12 P) (D : ℤ)
    (hS : P.stageScale=D) (hB : P.weightScale=D)
    {e u : R} (he : e*e=e) (hd : (D:R)*u=e)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤12) :
    cond (normalizedA P u) (normalizedB P u) t=e := by
  have hh := paid_moment hc t ht
  rw [hS,hB] at hh
  have hraw : cond (matrix P) P.w t = D^(t.order:ℕ) := by
    change cond (matrix P) P.w t = D*D^((t.order:ℕ)-1) at hh
    rw [hh,mul_comm D,←pow_succ]
    congr 1
    have := t.order.pos
    omega
  have H := scaled_order_value (matrix P) P.w t D u hraw
  change cond (normalizedA P u) (normalizedB P u) t = ((D:R)*u)^(t.order:ℕ) at H
  rwa [hd,(show IsIdempotentElem e from he).pow_eq (Nat.ne_of_gt t.order.pos)] at H

private theorem scaled_residual (P : Packet 18) (D q n : ℤ) (u : R)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)=13)
    (h : q*(cond (matrix P) P.w t-D^13)=n*D^13) :
    (q:R)*(cond (normalizedA P u) (normalizedB P u) t-((D:R)*u)^13)=
      (n:R)*((D:R)*u)^13 := by
  have H := congrArg (Int.castRingHom R) h
  simp only [map_mul,map_sub,map_pow] at H
  change (q:R)*(((cond (matrix P) P.w t:ℤ):R)-(D:R)^13)=(n:R)*(D:R)^13 at H
  change (q:R)*(cond (u • (matrix P).map (Int.castRingHom R))
       (u • ((Int.castRingHom R) ∘ P.w)) t-((D:R)*u)^13)=_
  rw [scale_integer_condition,ht,mul_pow]
  calc
    _ = ((q:R)*(((cond (matrix P) P.w t:ℤ):R)-(D:R)^13))*u^13 := by ring
    _ = _ := by rw [H]; ring

private theorem projected_zero (P : Packet 18) (D q₀ n₀ q₁ n₁ a b : ℤ)
    {e u : R} (he : e*e=e) (hd : (D:R)*u=e)
    (t₀ t₁ : FiniteRootedTree) (ht₀ : (t₀.order:ℕ)=13) (ht₁ : (t₁.order:ℕ)=13)
    (hc₀ : cond (normalizedA P u) (normalizedB P u) t₀=e)
    (hc₁ : cond (normalizedA P u) (normalizedB P u) t₁=e)
    (raw₀ : q₀*(cond (matrix P) P.w t₀-D^13)=n₀*D^13)
    (raw₁ : q₁*(cond (matrix P) P.w t₁-D^13)=n₁*D^13)
    (bez : a*n₀+b*n₁=1) : e=0 := by
  have ep : e^13=e := (show IsIdempotentElem e from he).pow_eq (by decide)
  have cut₀ := scaled_residual P D q₀ n₀ u t₀ ht₀ raw₀
  have cut₁ := scaled_residual P D q₁ n₁ u t₁ ht₁ raw₁
  rw [hd,ep,hc₀,sub_self,mul_zero] at cut₀
  rw [hd,ep,hc₁,sub_self,mul_zero] at cut₁
  have h := congrArg (Int.castRingHom R) bez
  simp only [map_add,map_mul,map_one] at h
  change (a:R)*(n₀:R)+(b:R)*(n₁:R)=1 at h
  calc
    e = ((a:R)*(n₀:R)+(b:R)*(n₁:R))*e := by rw [h,one_mul]
    _ = (a:R)*((n₀:R)*e)+(b:R)*((n₁:R)*e) := by ring
    _ = 0 := by rw [←cut₀,←cut₁,mul_zero,mul_zero,zero_add]

private theorem projected_diag (P : Packet 18) (D : ℤ) (u : R)
    (h : (60:ℤ)*matrix P 1 1=D) :
    (60:R)*normalizedA P u 1 1=(D:R)*u := by
  have H := congrArg (Int.castRingHom R) h
  simp only [map_mul,Int.coe_castRingHom,Int.cast_ofNat] at H
  change (60:R)*(u*(matrix P 1 1:R))=(D:R)*u
  rw [← H]
  ring

/-- A literal width-18 tableau when the two inverse denominators exist on
complementary idempotents. No clean or characteristic hypothesis is used. -/
theorem exists_exact_of_projected_scales [Nontrivial R]
    {e u v : R} (he : e*e=e)
    (hd₀ : (D₀:R)*u=e) (hd₁ : (D₁:R)*v=1-e)
    (hs₀ : e*u=u) (hs₁ : (1-e)*v=v) : WidthEighteen R := by
  let A₀ := normalizedA P₀ u
  let A₁ := normalizedA P₁ v
  let b₀ := normalizedB P₀ u
  let b₁ := normalizedB P₁ v
  have he' := complement he
  have hz₀ : (1-e)*u=0 := by rw [sub_mul,one_mul,hs₀,sub_self]
  have hz₁ : e*v=0 := by
    calc
      e*v = e*((1-e)*v) := by rw [hs₁]
      _ = 0 := by rw [←mul_assoc,orthogonal he,zero_mul]
  have bcu₀ : e•b₀=b₀ := by simp only [b₀,normalizedB,smul_smul,hs₀]
  have bcv₁ : (1-e)•b₁=b₁ := by simp only [b₁,normalizedB,smul_smul,hs₁]
  have ac₁ : e•A₁=0 := by simp only [A₁,normalizedA,smul_smul,hz₁,zero_smul]
  have ac₀ : (1-e)•A₀=0 := by simp only [A₀,normalizedA,smul_smul,hz₀,zero_smul]
  have bc₁ : e•b₁=0 := by simp only [b₁,normalizedB,smul_smul,hz₁,zero_smul]
  have bc₀ : (1-e)•b₀=0 := by simp only [b₀,normalizedB,smul_smul,hz₀,zero_smul]
  have left (t : FiniteRootedTree) : e*cond (A₀+A₁) (b₀+b₁) t=cond A₀ b₀ t :=
    cut_sum he ac₁ bc₁ bcu₀ t
  have right (t : FiniteRootedTree) :
      (1-e)*cond (A₀+A₁) (b₀+b₁) t=cond A₁ b₁ t := by
    simpa only [add_comm] using cut_sum (U:=A₁) he' ac₀ bc₀ bcv₁ t
  refine ⟨A₀+A₁,b₀+b₁,?_,?_,?_,?_,?_⟩
  · intro i j hij
    change normalizedA P₀ u i j + normalizedA P₁ v i j=0
    rw [normalized_lower P₀ u hij,normalized_lower P₁ v hij,zero_add]
  · change DIRK12RationalEighteenFlag.targetA u 0 0+
        DIRK12RationalEighteenCompanionFlag.targetA v 0 0=0
    rw [DIRK12RationalEighteenFlag.first_diag,DIRK12RationalEighteenCompanionFlag.first_diag,zero_add]
  · change (60:R)*(A₀ 1 1+A₁ 1 1)=1
    rw [mul_add,projected_diag P₀ D₀ u (by decide +kernel),
      projected_diag P₁ D₁ v (by decide +kernel),hd₀,hd₁]
    ring
  · intro t ht
    change cond (A₀+A₁) (b₀+b₁) t=1
    calc
      _ = e*cond (A₀+A₁) (b₀+b₁) t+(1-e)*cond (A₀+A₁) (b₀+b₁) t := by ring
      _ = 1 := by
        rw [left t,right t,
          branch_order P₀ DIRK12RationalEighteenFlag.receipts D₀ rfl rfl he hd₀ t ht,
          branch_order P₁ DIRK12RationalEighteenCompanionFlag.receipts D₁ rfl rfl he' hd₁ t ht]
        ring
  · intro H13
    have lc (t : FiniteRootedTree) (ht : (t.order:ℕ)=13) : cond A₀ b₀ t=e := by
      have H : cond (A₀+A₁) (b₀+b₁) t=1 := H13 t (le_of_eq ht)
      rw [←left t,H,mul_one]
    have rc (t : FiniteRootedTree) (ht : (t.order:ℕ)=13) : cond A₁ b₁ t=1-e := by
      have H : cond (A₀+A₁) (b₀+b₁) t=1 := H13 t (le_of_eq ht)
      rw [←right t,H,mul_one]
    have z₀ : e=0 :=
      projected_zero P₀ D₀ 246343680 67 1034643456 (-1003) (-494) (-33) he hd₀
        DIRK12RationalEighteenFlag.bush13 DIRK12RationalEighteenFlag.mixed13
        (by decide +kernel) (by decide +kernel)
        (lc _ (by decide +kernel)) (lc _ (by decide +kernel))
        DIRK12RationalEighteenFlag.integer_bush_scaled
        DIRK12RationalEighteenFlag.integer_mixed_scaled DIRK12RationalEighteenFlag.two_prime_products
    have z₁ : 1-e=0 :=
      projected_zero P₁ D₁ 2604589449960960 654475009 260458944996096 (-225535403)
        (-24082298) (-69883761) he' hd₁
        DIRK12RationalEighteenCompanionFlag.bush13 DIRK12RationalEighteenCompanionFlag.mixed13
        (by decide +kernel) (by decide +kernel)
        (rc _ (by decide +kernel)) (rc _ (by decide +kernel))
        DIRK12RationalEighteenCompanionFlag.integer_bush_scaled
        DIRK12RationalEighteenCompanionFlag.integer_mixed_scaled
        DIRK12RationalEighteenCompanionFlag.two_prime_products
    have h1 : (1:R)=0 := by simpa only [z₀,sub_zero] using z₁
    exact one_ne_zero h1

end RKResearch.Certified.DIRK12EighteenPortfolio

#print axioms RKResearch.Certified.DIRK12EighteenPortfolio.exists_exact_of_projected_scales
