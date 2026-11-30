module

public import ShortKernelBase
public import BanachRoot
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace ERKShort
namespace Box
def bound (a : Box) (x : ℝ) : Prop := (a.lo:ℝ)≤x*(U:ℝ) ∧ x*(U:ℝ)≤(a.hi:ℝ)
theorem u_pos : (0:ℝ)<(U:ℝ) := by exact_mod_cast (show (0:Int)<U by decide)
theorem fl_le (n : Int) {d : Int} (hd : 0<d) : (((n/d):Int):ℝ) ≤ (n:ℝ)/(d:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).2
  exact_mod_cast Int.ediv_mul_le n (Int.ne_of_gt hd)
theorem ceil_ge (n : Int) {d : Int} (hd : 0<d) : (n:ℝ)/(d:ℝ) ≤ ((-((-n)/d):Int):ℝ) := by
  have h := fl_le (-n) hd
  push_cast at h ⊢
  rw [neg_div] at h; linarith
theorem fdiv_le (n d : Int) (hd : d≠0) : ((floorDiv n d:Int):ℝ)≤(n:ℝ)/(d:ℝ) := by
  by_cases hn : d<0
  · simp only [floorDiv,if_pos hn]
    simpa using fl_le (-n) (show 0< -d by omega)
  · simp [floorDiv,hn,fl_le n (show 0<d by omega)]
theorem fceil_ge (n d : Int) (hd : d≠0) : (n:ℝ)/(d:ℝ)≤((-floorDiv (-n) d:Int):ℝ) := by
  have hh:=fdiv_le (-n) d hd
  push_cast at *; rw [neg_div] at hh; linarith

theorem bound_rat (n : Int) (d : Nat) (hd : 0<d) : (literal n d).bound ((n:ℝ)/d) := by
  have hd' : (0:Int)< d := by exact_mod_cast hd
  have ul := fl_le (n*U) hd'
  have uh := ceil_ge (n*U) hd'
  change (((n*U/(d:Int)):Int):ℝ) ≤ ((n:ℝ)/d)*(U:ℝ) ∧
    ((n:ℝ)/d)*(U:ℝ) ≤ ((-((-n*U)/(d:Int)):Int):ℝ)
  rw [show (-n)*U= -(n*U) by ring,show ((n:ℝ)/d)*(U:ℝ)=(n:ℝ)*U/d by ring]
  exact ⟨by simpa only [Int.cast_mul,Int.cast_natCast] using ul,
         by simpa only [Int.cast_mul,Int.cast_natCast] using uh⟩
theorem bound_point (i : Int) : (point i).bound ((i:ℝ)/U) := by
  simp [bound,point,ne_of_gt u_pos]
theorem bound_add {a b : Box} {x y : ℝ} (ha : a.bound x) (hb : b.bound y) :
    (a.add b).bound (x+y) := by
  simp only [bound,add,Int.cast_add] at *; constructor <;> nlinarith only [ha.1,ha.2,hb.1,hb.2]
theorem bound_neg {a : Box} {x : ℝ} (ha : a.bound x) : a.neg.bound (-x) := by
  simp only [bound,neg,Int.cast_neg] at *; constructor <;> nlinarith only [ha.1,ha.2]

private theorem ends_mul {a b x : ℝ} (hx : a≤x ∧ x≤b) (z : ℝ) :
    min (a*z) (b*z)≤x*z ∧ x*z≤max (a*z) (b*z) := by
  rcases le_total 0 z with hp | hn
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right hx.1 hp),
      (mul_le_mul_of_nonneg_right hx.2 hp).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right hx.2 hn),
      (mul_le_mul_of_nonpos_right hx.1 hn).trans (le_max_left ..)⟩

private theorem four_corners {a b c d x y : ℝ} (hx : a≤x ∧ x≤b) (hy : c≤y ∧ y≤d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d))≤x*y ∧
      x*y≤max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have ha:=ends_mul hx c; have hb:=ends_mul hx d; have h:=ends_mul hy x
  rw [mul_comm c x,mul_comm d x,mul_comm y x] at h
  constructor
  · refine le_trans (le_min ?_ ?_) h.1
    · refine le_trans (le_min ?_ ?_) ha.1
      · exact (min_le_left ..).trans (min_le_left ..)
      · exact (min_le_right ..).trans (min_le_left ..)
    · refine le_trans (le_min ?_ ?_) hb.1
      · exact (min_le_left ..).trans (min_le_right ..)
      · exact (min_le_right ..).trans (min_le_right ..)
  · refine le_trans h.2 (max_le ?_ ?_)
    · refine le_trans ha.2 (max_le ?_ ?_)
      · exact (le_max_left ..).trans (le_max_left ..)
      · exact (le_max_left ..).trans (le_max_right ..)
    · refine le_trans hb.2 (max_le ?_ ?_)
      · exact (le_max_right ..).trans (le_max_left ..)
      · exact (le_max_right ..).trans (le_max_right ..)

theorem bound_mul {a b : Box} {x y : ℝ} (ha : a.bound x) (hb : b.bound y) :
    (a.mul b).bound (x*y) := by
  let l := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let h := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have pos : (0:Int)<U := by decide
  have lower:=fl_le l pos; have upper:=ceil_ge h pos
  have ev:=four_corners ha hb
  have eh : (l:ℝ)≤(x*(U:ℝ))*(y*(U:ℝ)) ∧ (x*(U:ℝ))*(y*(U:ℝ))≤(h:ℝ) := by
    dsimp only [l,h]; push_cast; exact ev
  change (((l/U):Int):ℝ) ≤ (x*y)*(U:ℝ) ∧ (x*y)*(U:ℝ)≤((-((-h)/U):Int):ℝ)
  constructor
  · apply lower.trans; apply (div_le_iff₀ u_pos).2; nlinarith only [eh.1]
  · apply le_trans _ upper; apply (le_div_iff₀ u_pos).2; nlinarith only [eh.2]

private theorem inverses {a b x : ℝ} (hx : a≤x ∧ x≤b) (s : b<0 ∨ 0<a) :
    1/b≤1/x ∧ 1/x≤1/a := by
  rcases s with hn | hp
  · have hp' : 0< -b := by linarith
    have hxp : 0< -x := by linarith [hx.2]
    have l:=one_div_le_one_div_of_le hp' (show -b≤-x by linarith [hx.2])
    have r:=one_div_le_one_div_of_le hxp (show -x≤-a by linarith [hx.1])
    simp only [div_neg] at l r; constructor <;> linarith
  · exact ⟨one_div_le_one_div_of_le (hp.trans_le hx.1) hx.2,one_div_le_one_div_of_le hp hx.1⟩

theorem bound_inv {a v : Box} {x : ℝ} (ha : a.bound x) (iv : a.inv?=some v) :
    x≠0 ∧ v.bound x⁻¹ := by
  simp only [inv?] at iv
  split at iv
  next test =>
    have sg : (a.hi:ℝ)<0 ∨ 0<(a.lo:ℝ) := by
      simp only [Bool.or_eq_true,decide_eq_true_eq] at test
      exact_mod_cast test
    cases iv
    have hx0 : x≠0 := by intro h; subst x; simp only [bound,zero_mul] at ha; rcases sg with h|h <;> linarith [ha.1,ha.2]
    have hh0 : (a.hi:Int)≠0 := by
      intro h; have hz : (a.hi:ℝ)=0 := by exact_mod_cast h
      rcases sg with hh|hh <;> linarith [ha.1,ha.2]
    have hl0 : (a.lo:Int)≠0 := by
      intro h; have hz : (a.lo:ℝ)=0 := by exact_mod_cast h
      rcases sg with hh|hh <;> linarith [ha.1,ha.2]
    have hhi : (a.hi:ℝ)≠0 := by exact_mod_cast hh0
    have hlo : (a.lo:ℝ)≠0 := by exact_mod_cast hl0
    have uu : (U:ℝ)≠0 := ne_of_gt u_pos
    have c:=inverses ha sg
    have d:=fdiv_le (U*U) a.hi hh0; have e:=fceil_ge (U*U) a.lo hl0
    push_cast at d e
    refine ⟨hx0,?_,?_⟩
    · apply d.trans
      calc (U:ℝ)*U/a.hi = U*U*(1/(a.hi:ℝ)) := by ring
           _ ≤ U*U*(1/(x*U)) := mul_le_mul_of_nonneg_left c.1 (mul_self_nonneg (U:ℝ))
           _ = x⁻¹*(U:ℝ) := by field_simp
    · change x⁻¹*(U:ℝ) ≤ ((-floorDiv (-(U * U)) a.lo : Int) : ℝ)
      push_cast
      calc x⁻¹*(U:ℝ) = U*U*(1/(x*U)) := by field_simp
           _ ≤ U*U*(1/(a.lo:ℝ)) := mul_le_mul_of_nonneg_left c.2 (mul_self_nonneg (U:ℝ))
           _ = (U:ℝ)*U/a.lo := by ring
           _ ≤ -↑(floorDiv (-(U * U)) a.lo) := e
  next => contradiction

#print axioms bound_mul
#print axioms bound_inv
end Box
end ERKShort
