module
public import RKCert.ReviewedNative.Chronological.GlobalU
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix
open scoped Classical
noncomputable section
variable {K F : Type*} [Field K] [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- The single large-root assumption supplies all smaller group-scale requirements. -/
theorem large_group_scale (G h s : ℕ) (hG : 0<G) (hh : 2≤h) (hbig : 32*G*h*h*h≤s) :
    2*h≤s ∧ 3*h*G≤s ∧ h*h*h*(2*G+1)≤s ∧ G≤s ∧ 3*h≤s ∧ h+1≤s := by
  have h1 : h≤h*h*h := by
    calc
      h≤h*h := Nat.le_mul_of_pos_right _ (by omega)
      _≤h*h*h := Nat.le_mul_of_pos_right _ (by omega)
  have ha : 3*h*G≤32*G*h*h*h := by
    calc
      _≤(3*G)*(h*h*h) := by
        rw [show 3*h*G=3*G*h by ring]
        exact Nat.mul_le_mul_left _ h1
      _≤(32*G)*(h*h*h) := Nat.mul_le_mul_right _ (by omega)
      _=_ := by ring
  have hb : h*h*h*(2*G+1)≤32*G*h*h*h := by
    calc
      _≤h*h*h*(32*G) := Nat.mul_le_mul_left _ (by omega)
      _=_ := by ring
  have hc : 3*h≤3*h*G := Nat.le_mul_of_pos_right _ hG
  have hd : G≤3*h*G := by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (by omega))
  omega

theorem root_population_twice (m s : ℕ) (hs : s=Nat.sqrt m) (h : 3≤s) :
    m≤2*s^2 := by
  have he := Nat.lt_succ_sqrt m
  rw [←hs,show (s+1)*(s+1)=s^2+2*s+1 by ring] at he
  have hh := Nat.mul_le_mul_right s h
  nlinarith only [he,hh]

/-- Quantitative end of the three-sum argument. Constants are kept
loose here: the sharp leading coefficient follows by h→∞. -/
theorem three_sums_finish (h : ℕ) (hh : 120≤h) (S n Y P U : F)
    (hS : 0<S) (hn : 0≤n) (hnS : n≤S)
    (hY : (1-10/(h:F))*S≤Y) (hP : P≤n^2/S+50*S/(h:F))
    (hU : U≤(1+28/(h:F))*S) (hP0 : 0≤P) (hU0 : 0≤U)
    (hc : Y^2≤P*U) : (1-120/(h:F))*S≤n := by
  let t := 1/(h:F)
  let x := n/S
  have hhp : 0<(h:F) := Nat.cast_pos.mpr (by omega)
  have hh' : (120:F)≤h := by exact_mod_cast hh
  have ht : 0<t := one_div_pos.mpr hhp
  have ht' : t≤1/100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hx : 0≤x := div_nonneg hn hS.le
  have hx' : x≤1 := (div_le_iff₀ hS).mpr (by simpa only [one_mul] using hnS)
  have ht100 : (100:F)*t≤1 := by linarith
  have ht2 : 100*t*t≤t := by
    have he := mul_le_mul_of_nonneg_right ht100 ht.le
    nlinarith only [he]
  have hX : x^2≤x := by nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx')]
  have hY' : (1-10*t)≤Y/S := by
    apply (le_div_iff₀ hS).mpr
    convert hY using 1
    dsimp [t]
    ring
  have hP' : P/S≤x^2+50*t := by
    apply (div_le_iff₀ hS).mpr
    refine hP.trans_eq ?_
    dsimp [x,t]
    field_simp <;> ring
  have hU' : U/S≤1+28*t := by
    apply (div_le_iff₀ hS).mpr
    convert hU using 1
    dsimp [t]
    ring
  have hY0 : 0≤1-10*t := by linarith
  have hc' : (Y/S)^2≤(P/S)*(U/S) := by
    rw [div_pow,div_mul_div_comm,←pow_two]
    exact div_le_div_of_nonneg_right hc (sq_nonneg _)
  have he : (1-10*t)^2≤(x^2+50*t)*(1+28*t) :=
    ((sq_le_sq.mpr (by rw [abs_of_nonneg hY0,abs_of_nonneg (hY0.trans hY')]; exact hY')).trans hc').trans
      (mul_le_mul hP' hU' (div_nonneg hU0 hS.le) ((div_nonneg hP0 hS.le).trans hP'))
  have hb : (x^2+50*t)*(1+28*t)≤x+92*t := by
    have hh1 := mul_le_mul_of_nonneg_right (add_le_add_left hX (50*t)) (show 0≤1+28*t by linarith)
    have hh2 := mul_le_mul_of_nonneg_right hx' (show 0≤28*t by positivity)
    nlinarith only [hh1,hh2,ht2]
  have hn' : 1-120*t≤x := by nlinarith only [he.trans hb,sq_nonneg t,ht.le]
  apply (le_div_iff₀ hS).mp at hn'
  change (1-120*t)*S≤n at hn'
  convert hn' using 1
  dsimp [t]
  ring

/-- A large square-root threshold makes linear-in-order costs small
compared with the visible-root sum. -/
theorem visibleArea_absorbs_order (p C : ℕ) (h : max (8*C) 6≤Nat.sqrt (p/2)) :
    C*p≤visibleRootSum p := by
  let r := Nat.sqrt (p/2)
  have hr : 6≤r := (le_max_right _ _).trans h
  have hC : 8*C≤r := (le_max_left _ _).trans h
  have ha := visibleRootSum_sharp_lower p
  change 4*r^3≤3*visibleRootSum p+6*r^2 at ha
  have he : 6*r^2≤r^3 := by
    rw [show r^3=r*r^2 by ring]
    exact Nat.mul_le_mul_right _ hr
  have harea : r^3≤visibleRootSum p := by omega
  have hs := Nat.lt_succ_sqrt (p/2)
  change p/2<(r+1)*(r+1) at hs
  have hp : p≤8*r^2 := by
    have hh : (r+1)*(r+1)≤4*r^2 := by
      have h' : r+1≤2*r := by omega
      have h'' := Nat.mul_le_mul h' h'
      nlinarith only [h'']
    omega
  calc
    C*p≤C*(8*r^2) := Nat.mul_le_mul_left _ hp
    _=(8*C)*r^2 := by ring
    _≤r^3 := by rw [show r^3=r*r^2 by ring]; exact Nat.mul_le_mul_right _ hC
    _≤visibleRootSum p := harea

end
end RKResearch.Certified.Graded.Chronological
