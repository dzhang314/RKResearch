module
public import RKCert.ReviewedNative.Chronological.SharpFinite
import RKCert.ReviewedNative.ACWordDIRKUniform
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section

/-- At a fixed accuracy parameter h, a sufficiently large order
satisfies all of the elementary size inequalities. -/
theorem sharp_stage_threshold (h : ℕ) (hh : 120≤h) :
    ∃ p₀ : ℕ, ∀ p≥p₀, h≤Nat.sqrt (p/2) ∧ 0<p ∧ scaleCells h+1≤p ∧
      0<visibleRootSum p ∧ h*h*p≤visibleRootSum p ∧
      h*(2*(32*scaleGroup h*h*h*h)*(32*scaleGroup h*h*h*h))*
        (scaleGroup h*((32*scaleGroup h*h*h*h)+scaleGroup h))+
        h*scaleGroup h*Nat.sqrt p≤visibleRootSum p := by
  let G := scaleGroup h
  let B := 32*G*h*h*h
  let C := h*(2*B*B)*(G*(B+G))
  let D := h*G
  let r₀ := max h (max (max (8*(h*h)) 6) (max (C+D+2) 6))
  refine ⟨max (scaleCells h+1) (2*r₀*r₀),?_⟩
  intro p hp
  have hc : scaleCells h+1≤p := (le_max_left _ _).trans hp
  have hr₀ : r₀≤Nat.sqrt (p/2) := by
    apply Nat.le_sqrt.mpr
    have he := (le_max_right (scaleCells h+1) (2*r₀*r₀)).trans hp
    rw [show 2*r₀*r₀=2*(r₀*r₀) by ring] at he
    omega
  have hr : h≤Nat.sqrt (p/2) := (le_max_left _ _).trans hr₀
  have hh' : max (8*(h*h)) 6≤Nat.sqrt (p/2) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hr₀)
  have hcd : max (C+D+2) 6≤Nat.sqrt (p/2) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hr₀)
  have harea := visibleArea_absorbs_order p (h*h) hh'
  have hp' : 0<p := by omega
  have hAreaPos : 0<visibleRootSum p := (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp').trans_le harea
  exact ⟨hr,hp',hc,hAreaPos,harea,visibleArea_absorbs p C D hcd⟩

/-- A threshold depending only on h works simultaneously for all
fields and all tableaus that satisfy the paid word conditions. -/
theorem sharp_stage_fixed_accuracy (h : ℕ) (hh : 120≤h) :
    ∃ p₀ : ℕ, ∀ (p n : ℕ) (K : Type*) [Field K] (A : Matrix (Fin n) (Fin n) K) (b : Fin n→K),
      p₀≤p → RKResearch.Certified.Graded.HasACWordOrder p A b → A.IsLowerTriangular →
      h≤Nat.sqrt (p/2) ∧ (1-120/(h:ℚ))*(visibleRootSum p:ℚ)≤(n:ℚ) := by
  obtain ⟨p₀,hp₀⟩ := sharp_stage_threshold h hh
  refine ⟨p₀,?_⟩
  intro p n K _ A b hp hord hA
  obtain ⟨hr,hp',hc,harea,hlinear,hdiscard⟩ := hp₀ p hp
  let G := scaleGroup h
  let B := 32*G*h*h*h
  have hG : 0<G := scaleGroup_pos h (by omega)
  have hs := large_group_scale G h B hG (by omega) le_rfl
  have hB : h≤B := by omega
  exact ⟨hr,paidWord_sharp_stage_finite hord hA h B hh hB hs.2.2.2.1 le_rfl hp' hc harea hlinear hdiscard⟩

/-- The visible-root sum is asymptotically sharp; use only integer
square roots and rational arithmetic. The squared conclusion avoids
any analytic structure whatsoever on the tableau's coefficient field. -/
theorem sharp_stage_squared_of_fixed_accuracy (h p n : ℕ) (hh : 260≤h)
    (hr : h≤Nat.sqrt (p/2)) (hn : (1-120/(h:ℚ))*(visibleRootSum p:ℚ)≤(n:ℚ)) :
    2*(1-130/(h:ℚ))^2*(p:ℚ)^3≤9*(n:ℚ)^2 := by
  let r := Nat.sqrt (p/2)
  let t := 1/(h:ℚ)
  let R := (r:ℚ)
  have hhp : 0<(h:ℚ) := Nat.cast_pos.mpr (by omega)
  have hR : 0<R := Nat.cast_pos.mpr (by omega)
  have ht : 0<t := one_div_pos.mpr hhp
  have ht' : t≤1/260 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hh)
  have htR : 1≤t*R := by
    have he : (h:ℚ)≤R := by change (h:ℚ)≤(r:ℚ); exact_mod_cast hr
    calc
      1=(h:ℚ)*t := by dsimp [t]; field_simp
      _≤R*t := mul_le_mul_of_nonneg_right he ht.le
      _=_ := mul_comm _ _
  have hRone : 1≤R := by change (1:ℚ)≤(r:ℚ); exact_mod_cast (show 1≤r by omega)
  have ht130 : 0≤1-130*t := by linarith
  have ht120 : 0≤1-120*t := by linarith
  have hR2 : 0≤R^2 := sq_nonneg _
  have hR3 : 0≤R^3 := pow_nonneg hR.le _
  have hAreaNat := visibleRootSum_sharp_lower p
  have hArea : (4:ℚ)*R^3≤3*(visibleRootSum p:ℚ)+6*R^2 := by
    change 4*(r:ℚ)^3≤3*(visibleRootSum p:ℚ)+6*(r:ℚ)^2
    exact_mod_cast hAreaNat
  have hRsmall : R^2≤t*R^3 := by
    have he := mul_le_mul_of_nonneg_right htR hR2
    nlinarith only [he]
  have hArea' : (4-6*t)*R^3≤3*(visibleRootSum p:ℚ) := by
    nlinarith only [hArea,hRsmall]
  have hN' : (1-120*t)*(4-6*t)*R^3≤3*(n:ℚ) := by
    have he := mul_le_mul_of_nonneg_left hArea' ht120
    have hn' : (1-120*t)*(visibleRootSum p:ℚ)≤(n:ℚ) := by simpa only [t,div_eq_mul_inv,one_mul] using hn
    calc
      _≤(1-120*t)*(3*(visibleRootSum p:ℚ)) := by convert he using 1 <;> ring
      _≤_ := by nlinarith only [hn']
  have hrplus : (R+1)^3≤(1+7*t)*R^3 := by
    have he : R≤R^2 := by nlinarith only [mul_le_mul_of_nonneg_right hRone hR.le]
    have he' : (1:ℚ)≤R^2 := hRone.trans he
    nlinarith only [he,he',hRsmall]
  have hcoef : (1-130*t)*(1+7*t)≤(1-120*t)*(4-6*t)/4 := by
    nlinarith only [ht.le,sq_nonneg t]
  have hfinal : 4*(1-130*t)*(R+1)^3≤3*(n:ℚ) := by
    calc
      _≤4*(1-130*t)*((1+7*t)*R^3) :=
        mul_le_mul_of_nonneg_left hrplus (mul_nonneg (by norm_num) ht130)
      _≤(1-120*t)*(4-6*t)*R^3 := by
        have he := mul_le_mul_of_nonneg_right hcoef (show (0:ℚ)≤4*R^3 by positivity)
        nlinarith only [he]
      _≤_ := hN'
  have hsq := mul_le_mul hfinal hfinal (mul_nonneg (mul_nonneg (by norm_num) ht130)
    (pow_nonneg (by linarith : 0≤R+1) 3)) (by positivity : (0:ℚ)≤3*(n:ℚ))
  have hbound : 16*(1-130*t)^2*(R+1)^6≤9*(n:ℚ)^2 := by nlinarith only [hsq]
  have hpN : p≤2*(r+1)^2 := by
    have he := Nat.lt_succ_sqrt (p/2)
    change p/2<(r+1)*(r+1) at he
    rw [pow_two]
    omega
  have hpF : (p:ℚ)^3≤8*(R+1)^6 := by
    have he := Nat.pow_le_pow_left hpN 3
    have he' : (p:ℚ)^3≤(2*(R+1)^2)^3 := by
      change (p:ℚ)^3≤(2*((r:ℚ)+1)^2)^3
      exact_mod_cast he
    convert he' using 1 <;> ring
  rw [show (130:ℚ)/(h:ℚ)=130*t by dsimp [t]; ring]
  calc
    _≤(2*(1-130*t)^2)*(8*(R+1)^6) := mul_le_mul_of_nonneg_left hpF (by positivity)
    _≤_ := by convert hbound using 1 <;> ring

/-- Uniform eventual squared coefficient over arbitrary fields.
Equivalently, the liminf of stages / order^(3/2) is at least √2/3. -/
theorem paidWord_sharp_asymptotic_field (ε : ℚ) (hε : 0<ε) :
    ∃ p₀ : ℕ, ∀ (p n : ℕ) (K : Type*) [Field K] (A : Matrix (Fin n) (Fin n) K) (b : Fin n→K),
      p₀≤p → RKResearch.Certified.Graded.HasACWordOrder p A b → A.IsLowerTriangular →
      (2-ε)*(p:ℚ)^3≤9*(n:ℚ)^2 := by
  let h := max (520*ε.den) 260
  have hh : 260≤h := le_max_right _ _
  have hhp : (0:ℚ)<h := Nat.cast_pos.mpr (by omega)
  have hd : (0:ℚ)<ε.den := Nat.cast_pos.mpr ε.den_pos
  have hnum : (1:ℚ)≤ε.num := by
    exact_mod_cast (show (1:ℤ)≤ε.num from Rat.num_pos.mpr hε)
  have heq : ε*(ε.den:ℚ)=(ε.num:ℚ) := by
    calc
      ε*(ε.den:ℚ)=((ε.num:ℚ)/(ε.den:ℚ))*(ε.den:ℚ) := congrArg (fun x : ℚ=>x*(ε.den:ℚ)) (Rat.num_div_den ε).symm
      _=_ := div_mul_cancel₀ _ hd.ne'
  have hεd : (1:ℚ)≤ε*(ε.den:ℚ) := heq.symm ▸ hnum
  have hhden : (520:ℚ)*(ε.den:ℚ)≤h := by exact_mod_cast (le_max_left (520*ε.den) 260)
  have hcoeff : 2-ε≤2*(1-130/(h:ℚ))^2 := by
    have he : (520:ℚ)≤ε*(h:ℚ) := by
      have he' := mul_le_mul_of_nonneg_left hεd (by norm_num : (0:ℚ)≤520)
      have he'' := mul_le_mul_of_nonneg_left hhden hε.le
      nlinarith only [he',he'']
    have he' : 520/(h:ℚ)≤ε := (div_le_iff₀ hhp).mpr (by nlinarith only [he])
    ring_nf at he' ⊢
    nlinarith only [he',sq_nonneg ((h:ℚ)⁻¹)]
  obtain ⟨p₀,hp₀⟩ := sharp_stage_fixed_accuracy h (by omega)
  refine ⟨p₀,?_⟩
  intro p n K _ A b hp hord hA
  obtain ⟨hr,hn⟩ := hp₀ p n K A b hp hord hA
  exact (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (Nat.cast_nonneg _) 3)).trans
    (sharp_stage_squared_of_fixed_accuracy h p n hh hr hn)

/-- The same sharp coefficient holds uniformly over every nonzero
commutative unital ring. Take a maximal residue field before taking ranks. -/
theorem paidWord_sharp_asymptotic_ring (ε : ℚ) (hε : 0<ε) :
    ∃ p₀ : ℕ, ∀ (p n : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
      (A : Matrix (Fin n) (Fin n) R) (b : Fin n→R),
      p₀≤p → RKResearch.Certified.Graded.HasACWordOrder p A b → A.IsLowerTriangular →
      (2-ε)*(p:ℚ)^3≤9*(n:ℚ)^2 := by
  obtain ⟨p₀,hp₀⟩ := paidWord_sharp_asymptotic_field ε hε
  refine ⟨p₀,?_⟩
  intro p n R _ _ A b hp hord hA
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact hp₀ p n (R ⧸ I) (A.map f) (f ∘ b) hp (hord.map f) (hA.map f)

/-- Ordinary rooted-tree order implies the paid word conditions.
This is the sharp uniform lower coefficient for both DIRK and ERK. -/
theorem rk_sharp_asymptotic_ring (ε : ℚ) (hε : 0<ε) :
    ∃ p₀ : ℕ, ∀ (p n : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
      (A : Matrix (Fin n) (Fin n) R) (b : Fin n→R),
      p₀≤p → RKResearch.HasOrder p A b → A.IsLowerTriangular →
      (2-ε)*(p:ℚ)^3≤9*(n:ℚ)^2 := by
  obtain ⟨p₀,hp₀⟩ := paidWord_sharp_asymptotic_ring ε hε
  refine ⟨p₀,?_⟩
  intro p n R _ _ A b hp hord hA
  exact hp₀ p n R A b hp (fun t _ ht=>hord t ht) hA

end
end RKResearch.Certified.Graded.Chronological
