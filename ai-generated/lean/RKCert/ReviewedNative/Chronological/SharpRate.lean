module
public import RKCert.ReviewedNative.Chronological.SharpLimit
import RKCert.ReviewedNative.ACWordDIRKUniform
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section

theorem scaleGroup_pow_bound (h : ℕ) (hh : 2≤h) : scaleGroup h≤256*h^4 := by
  have h2 : 2≤h*h := by
    have := Nat.mul_le_mul hh hh
    omega
  have hc : scaleCells h≤3*h^2 := by
    unfold scaleCells
    rw [pow_two]
    nlinarith only [h2]
  have hw : scaleWindows h≤4*h^3 := by
    unfold scaleWindows
    have he := Nat.mul_le_mul_right h hc
    have h3 : 1≤h^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [he,h3]
  have hT : scaleT h+2≤34*h := by unfold scaleT; omega
  have hC : scaleCells h*(scaleT h+2)≤(3*h^2)*(34*h) := Nat.mul_le_mul hc hT
  have hW : scaleWindows h*scaleT h≤(4*h^3)*(32*h) := Nat.mul_le_mul_right _ hw
  unfold scaleGroup
  have h3 : h^3≤h^4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  nlinarith only [hC,hW,h3]

/-- A deliberately generous explicit polynomial threshold. Charging
the small groups by their grades is what reduces the required
power from the earlier conservative estimate to 44/3. -/
theorem sharp_stage_rate_sizes_cubed (h p : ℕ) (hh : 260≤h) (hp : 2^96*h^44≤p^3) :
    let G := scaleGroup h
    let B := 32*G*h*h*h
    h≤Nat.sqrt (p/2) ∧ 0<p ∧ scaleCells h+1≤p ∧ 0<visibleRootSum p ∧
      h*h*p≤visibleRootSum p ∧ 8*h*B^3+h*G*Nat.sqrt p≤visibleRootSum p := by
  let G := scaleGroup h
  let B := 32*G*h*h*h
  let r := Nat.sqrt (p/2)
  have hG : G≤256*h^4 := scaleGroup_pow_bound h (by omega)
  have hB : B≤8192*h^7 := by
    have he := Nat.mul_le_mul_right (32*h*h*h) hG
    change 32*G*h*h*h≤8192*h^7
    nlinarith only [he]
  have hpow (i j : ℕ) (hij : i≤j) : h^i≤h^j := Nat.pow_le_pow_right (by omega) hij
  have hp14 : 2*h^14≤p := by
    have he : (2*h^14)^3≤2^96*h^44 := by
      calc
        _=8*h^42 := by ring
        _≤2^96*h^44 := Nat.mul_le_mul (by decide) (hpow 42 44 (by decide))
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Nat.zero_le _) (he.trans hp)
  have h7 : h^7≤r := by
    apply Nat.le_sqrt.mpr
    rw [show h^7*h^7=h^14 by ring]
    omega
  have hrh : h≤r := by
    have he := hpow 1 7 (by decide)
    simpa only [pow_one] using he.trans h7
  have hr : 6≤r := by omega
  have hpp : 0<p := by
    have he : 0<2*h^14 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    exact he.trans_le hp14
  have hs := Nat.lt_succ_sqrt (p/2)
  change p/2<(r+1)*(r+1) at hs
  have hp8 : p≤8*r^2 := by
    have he : (r+1)*(r+1)≤4*r^2 := by
      have he' : r+1≤2*r := by omega
      have he'' := Nat.mul_le_mul he' he'
      nlinarith only [he'']
    omega
  have hr3 : 2^43*h^22≤r^3 := by
    have he := hp.trans (Nat.pow_le_pow_left hp8 3)
    have he' : 2^95*h^44≤512*(r^3)^2 := by
      have hnum := Nat.mul_le_mul_right (h^44) (by decide : 2^95≤2^96)
      have he'' := hnum.trans he
      nlinarith only [he'']
    have he'' : 512*(2^43*h^22)^2≤512*(r^3)^2 := by
      convert he' using 1 <;> ring
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
      (Nat.le_of_mul_le_mul_left he'' (by decide))
  have hArea : r^3≤visibleRootSum p := by
    have he := visibleRootSum_sharp_lower p
    change 4*r^3≤3*visibleRootSum p+6*r^2 at he
    have he' : 6*r^2≤r^3 := by
      rw [show r^3=r*r^2 by ring]
      exact Nat.mul_le_mul_right _ hr
    omega
  have hroot : Nat.sqrt p≤4*r := by
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    have he : (4*r+1)*(4*r+1)=16*r^2+8*r+1 := by ring
    rw [he]
    omega
  have hlin : h*h*p≤visibleRootSum p := by
    have h8 : 8*h*h≤r := by
      have ha : 8≤h := by omega
      have hb := Nat.mul_le_mul_right (h*h) ha
      have hc := hpow 3 7 (by decide)
      calc
        _≤h^3 := by nlinarith only [hb]
        _≤_ := hc.trans h7
    calc
      _≤h*h*(8*r^2) := Nat.mul_le_mul_left _ hp8
      _≤r^3 := by
        have he := Nat.mul_le_mul_right (r^2) h8
        nlinarith only [he]
      _≤_ := hArea
  have hsmall : 2*(8*h*B^3)≤r^3 := by
    have he := Nat.pow_le_pow_left hB 3
    have he' := Nat.mul_le_mul_left (16*h) he
    have he'' : 2*(8*h*B^3)≤2^43*h^22 := by nlinarith only [he']
    exact he''.trans hr3
  have htail : 2*(h*G*Nat.sqrt p)≤r^3 := by
    have h8 : 8*h*G≤r^2 := by
      have he := Nat.mul_le_mul_left (8*h) hG
      have he' : 8*h*G≤2048*h^5 := by nlinarith only [he]
      have hh2 : 2048≤h^2 := by
        have he := Nat.mul_le_mul hh hh
        nlinarith only [he]
      have h7' : 2048*h^5≤h^7 := by
        have he := Nat.mul_le_mul_right (h^5) hh2
        nlinarith only [he]
      exact (he'.trans (h7'.trans h7)).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
    calc
      _≤2*(h*G*(4*r)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hroot)
      _≤r^3 := by
        have he := Nat.mul_le_mul_right r h8
        nlinarith only [he]
  have hc : scaleCells h+1≤p := by
    have he : scaleCells h+1≤4*h^2 := by unfold scaleCells; have := Nat.mul_le_mul hh hh; nlinarith
    have he' : 2*h^2≤h^14 := by
      have he'' := Nat.mul_le_mul_right (h^2) (by omega : 2≤h)
      have hc3 := hpow 3 14 (by decide)
      nlinarith only [he'',hc3]
    exact he.trans ((show 4*h^2≤2*h^14 by nlinarith only [he']).trans hp14)
  have hpArea : 0<visibleRootSum p := (Nat.pow_pos (by omega : 0<r)).trans_le hArea
  change h≤r ∧ 0<p ∧ scaleCells h+1≤p ∧ 0<visibleRootSum p ∧ h*h*p≤visibleRootSum p ∧ 8*h*B^3+h*G*Nat.sqrt p≤visibleRootSum p
  exact ⟨hrh,hpp,hc,hpArea,hlin,by omega⟩

/-- An explicit two-parameter finite bound giving the sharp lower
coefficient with error O(p^(-3/44)) after normalizing by p^(3/2).
The large numerical threshold is not optimized. -/
theorem paidWord_sharp_rate_field_cubed {K : Type*} [Field K] {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (h : ℕ) (hh : 260≤h) (hp : 2^96*h^44≤p^3) :
    2*(1-130/(h:ℚ))^2*(p:ℚ)^3≤9*(n:ℚ)^2 := by
  let G := scaleGroup h
  let B := 32*G*h*h*h
  obtain ⟨hr,hp',hc,hArea,hlinear,hdiscard⟩ := sharp_stage_rate_sizes_cubed h p hh hp
  have hsc := large_group_scale G h B (scaleGroup_pos h (by omega)) (by omega) le_rfl
  have hn := paidWord_sharp_stage_finite_cubic hord hA h B (by omega)
    (by omega) hsc.2.2.2.1 le_rfl hp' hc hArea hlinear hdiscard
  exact sharp_stage_squared_of_fixed_accuracy h p n hh hr hn

/-- The quantitative rate is uniform over all nonzero commutative rings. -/
theorem paidWord_sharp_rate_ring_cubed {R : Type*} [CommRing R] [Nontrivial R] {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {b : Fin n→R}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (h : ℕ) (hh : 260≤h) (hp : 2^96*h^44≤p^3) :
    2*(1-130/(h:ℚ))^2*(p:ℚ)^3≤9*(n:ℚ)^2 := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact paidWord_sharp_rate_field_cubed (hord.map f) (hA.map f) h hh hp

/-- Ordinary order-p DIRK (and hence ERK) methods satisfy the explicit
quantitative lower bound. Choosing h=floor((p^3/2^96)^(1/44))
recovers the p^(3/2-3/44) lower remainder exponent. -/
theorem rk_sharp_rate_ring_cubed {R : Type*} [CommRing R] [Nontrivial R] {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {b : Fin n→R}
    (hord : RKResearch.HasOrder p A b) (hA : A.IsLowerTriangular)
    (h : ℕ) (hh : 260≤h) (hp : 2^96*h^44≤p^3) :
    2*(1-130/(h:ℚ))^2*(p:ℚ)^3≤9*(n:ℚ)^2 :=
  paidWord_sharp_rate_ring_cubed (fun t _ ht=>hord t ht) hA h hh hp

/-- The condition used by the initial exponent 1/15 certificate
implies the sharper cubed threshold. -/
theorem sharp_rate_threshold_imp (h p : ℕ) (hh : 260≤h) (hp : 2^50*h^15≤p) :
    2^96*h^44≤p^3 := by
  have he := Nat.pow_le_pow_left hp 3
  have he' := Nat.mul_le_mul (by decide : 2^96≤2^150) (Nat.pow_le_pow_right (by omega : 0<h) (by decide : 44≤45))
  exact he'.trans (by convert he using 1 <;> ring)

/-- The original threshold statement is preserved. -/
theorem sharp_stage_rate_sizes (h p : ℕ) (hh : 260≤h) (hp : 2^50*h^15≤p) :
    let G := scaleGroup h
    let B := 32*G*h*h*h
    h≤Nat.sqrt (p/2) ∧ 0<p ∧ scaleCells h+1≤p ∧ 0<visibleRootSum p ∧
      h*h*p≤visibleRootSum p ∧ 8*h*B^3+h*G*Nat.sqrt p≤visibleRootSum p :=
  sharp_stage_rate_sizes_cubed h p hh (sharp_rate_threshold_imp h p hh hp)

theorem paidWord_sharp_rate_field {K : Type*} [Field K] {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {b : Fin n→K}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (h : ℕ) (hh : 260≤h) (hp : 2^50*h^15≤p) :
    2*(1-130/(h:ℚ))^2*(p:ℚ)^3≤9*(n:ℚ)^2 :=
  paidWord_sharp_rate_field_cubed hord hA h hh (sharp_rate_threshold_imp h p hh hp)

/-- The quantitative rate is uniform over all nonzero commutative rings. -/
theorem paidWord_sharp_rate_ring {R : Type*} [CommRing R] [Nontrivial R] {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {b : Fin n→R}
    (hord : RKResearch.Certified.Graded.HasACWordOrder p A b) (hA : A.IsLowerTriangular)
    (h : ℕ) (hh : 260≤h) (hp : 2^50*h^15≤p) :
    2*(1-130/(h:ℚ))^2*(p:ℚ)^3≤9*(n:ℚ)^2 := by
  obtain ⟨I,hI⟩ := Ideal.exists_maximal R
  let _ := hI
  let _ := Ideal.Quotient.field I
  let f := Ideal.Quotient.mk I
  exact paidWord_sharp_rate_field (hord.map f) (hA.map f) h hh hp

/-- Ordinary order-p DIRK (and hence ERK) methods satisfy the explicit
quantitative lower bound. Choosing h=floor((p/2^50)^(1/15))
recovers the p^(3/2-1/15) lower remainder exponent. -/
theorem rk_sharp_rate_ring {R : Type*} [CommRing R] [Nontrivial R] {p n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {b : Fin n→R}
    (hord : RKResearch.HasOrder p A b) (hA : A.IsLowerTriangular)
    (h : ℕ) (hh : 260≤h) (hp : 2^50*h^15≤p) :
    2*(1-130/(h:ℚ))^2*(p:ℚ)^3≤9*(n:ℚ)^2 :=
  paidWord_sharp_rate_ring (fun t _ ht=>hord t ht) hA h hh hp

end
end RKResearch.Certified.Graded.Chronological
