module

public import RootData
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ERK12Native.Root
open Set
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem ceval_cons (a : Int) (p : List Int) (x : ℝ) :
    ev x (a::p) = (a:ℝ) + x*ev x p := rfl
private theorem ceval_nil (x : ℝ) : ev x ([] : List Int)=0 := rfl
private theorem ceval_single (x : ℝ) (a : Int) : ev x [a]=(a:ℝ) := by
  rw [ceval_cons,ceval_nil,mul_zero,add_zero]

theorem continuous_ev (p : List Int) : Continuous (fun v : ℝ=>ev v p) := by
  induction p with
  | nil => simpa only [ceval_nil] using (continuous_const : Continuous (fun _ : ℝ => (0:ℝ)))
  | cons a p ih =>
    simp only [ceval_cons]
    exact continuous_const.add (continuous_id.mul ih)

private theorem eval_pos (p : List Int) (x : ℝ) (hx : 0≤x) : 0≤ev x (pos p) := by
  induction p with
  | nil => simp [pos,ceval_nil]
  | cons a p ih =>
    have h : (0:ℝ)≤((max a 0 : Int):ℝ) := by exact_mod_cast (le_max_right a (0:Int))
    change 0≤ev x (max a 0 :: pos p)
    rw [ceval_cons]
    exact add_nonneg h (mul_nonneg hx ih)

private theorem eval_neg (p : List Int) (x : ℝ) (hx : 0≤x) : ev x (neg p)≤0 := by
  induction p with
  | nil => simp [neg,ceval_nil]
  | cons a p ih =>
    have h : ((min a 0 : Int):ℝ)≤0 := by exact_mod_cast (min_le_right a (0:Int))
    change ev x (min a 0 :: neg p)≤0
    rw [ceval_cons]
    exact add_nonpos h (mul_nonpos_of_nonneg_of_nonpos hx ih)

private theorem eval_mono_pos (p : List Int) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    ev a (pos p)≤ev b (pos p) := by
  induction p with
  | nil => simp [pos,ceval_nil]
  | cons j p ih =>
    change ev a (max j 0 :: pos p)≤ev b (max j 0 :: pos p)
    simp only [ceval_cons]
    exact add_le_add_right
      ((mul_le_mul_of_nonneg_right hab (eval_pos p a ha)).trans
        (mul_le_mul_of_nonneg_left ih (ha.trans hab))) _

private theorem eval_anti_neg (p : List Int) {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    ev b (neg p)≤ev a (neg p) := by
  induction p with
  | nil => simp [neg,ceval_nil]
  | cons j p ih =>
    change ev b (min j 0 :: neg p)≤ev a (min j 0 :: neg p)
    simp only [ceval_cons]
    exact add_le_add_right
      ((mul_le_mul_of_nonneg_left ih (ha.trans hab)).trans
        (mul_le_mul_of_nonpos_right hab (eval_neg p a ha))) _

private theorem hnum_real (a d : Int) (p : List Int) (hd : (d:ℝ)≠0) :
    (hnum a d p:ℝ) = ev ((a:ℝ)/(d:ℝ)) p*(d:ℝ)^p.length := by
  exact hnum_eq ((a:ℝ)/(d:ℝ)) a d (div_mul_cancel₀ _ hd) p

/-- An independently checked lower integer numerator implies positivity throughout the interval. -/
theorem lower_sound (p : List Int) (a b d : Int) (hd : 0<d) (ha : 0≤a)
    {x : ℝ} (hx : (a:ℝ)/(d:ℝ)≤x ∧ x≤(b:ℝ)/(d:ℝ))
    (h : 0 < lowerNum p a b d) : 0 < ev x p := by
  have dpos : (0:ℝ)<(d:ℝ) := by exact_mod_cast hd
  have apos : (0:ℝ)≤(a:ℝ) := by exact_mod_cast ha
  have aa : 0≤(a:ℝ)/(d:ℝ) := div_nonneg apos dpos.le
  have hb := eval_mono_pos p aa hx.1
  have hc := eval_anti_neg p (aa.trans hx.1) hx.2
  have hh : (lowerNum p a b d:ℝ) =
    (ev ((a:ℝ)/(d:ℝ)) (pos p)+ev ((b:ℝ)/(d:ℝ)) (neg p))*(d:ℝ)^p.length := by
    rw [lowerNum,Int.cast_add,hnum_real a d _ dpos.ne', hnum_real b d _ dpos.ne']
    simp only [pos,neg,List.length_map,add_mul]
  have upper : (lowerNum p a b d:ℝ) ≤ ev x p*(d:ℝ)^p.length := by
    rw [hh,eval_split x p]
    exact mul_le_mul_of_nonneg_right (add_le_add hb hc) (pow_nonneg dpos.le _)
  have hpos : (0:ℝ)<(lowerNum p a b d:ℝ) := by exact_mod_cast h
  exact pos_of_mul_pos_left (hpos.trans_le upper) (pow_nonneg dpos.le _)

noncomputable def lo : ℝ := (bracketLo:ℝ)/(bracketDen:ℝ)
noncomputable def hi : ℝ := (bracketHi:ℝ)/(bracketDen:ℝ)
noncomputable def tVal (v : ℝ) : ℝ := ev v tNum/(tDen:ℝ)
noncomputable def sSq (v : ℝ) : ℝ := ev v s2Num/(s2Den:ℝ)
noncomputable def bushVal (v : ℝ) : ℝ := ev v bushNum/(bushDen:ℝ)

private theorem rootDenPos : (0:ℝ)<(bracketDen:ℝ) := by exact_mod_cast scales.1
theorem root_exists : ∃ v ∈ Icc lo hi, ev v rootPoly=0 := by
  have hlohi : lo≤hi := by
    apply div_le_div_of_nonneg_right _ rootDenPos.le
    exact_mod_cast bracketGuards.2.1.le
  have hl : (0:ℝ)<(hnum bracketLo bracketDen rootPoly:ℝ) := by
    exact_mod_cast bracketSigns.1
  have hh : (hnum bracketHi bracketDen rootPoly:ℝ)<(0:ℝ) := by
    exact_mod_cast bracketSigns.2
  rw [hnum_real _ _ _ rootDenPos.ne'] at hl hh
  have hl' : 0<ev lo rootPoly := pos_of_mul_pos_left hl (pow_nonneg rootDenPos.le _)
  have hh' : ev hi rootPoly<0 := neg_of_mul_neg_left hh (pow_nonneg rootDenPos.le _)
  have hz : (0:ℝ) ∈ Icc (ev hi rootPoly) (ev lo rootPoly) := ⟨hh'.le,hl'.le⟩
  exact intermediate_value_Icc' hlohi (continuous_ev rootPoly).continuousOn hz

theorem inside_positive (p : List Int) {v : ℝ} (hv : v ∈ Icc lo hi)
    (h : 0<lowerNum p bracketLo bracketHi bracketDen) : 0<ev v p :=
  lower_sound _ _ _ _ scales.1 bracketGuards.1.le hv h

private theorem v_bounds {v : ℝ} (hv : v ∈ Icc lo hi) :
    1/2 < v ∧ v < 3/5 := by
  have h1 : (bracketDen:ℝ)<2*(bracketLo:ℝ) := by exact_mod_cast bracketGuards.2.2.1
  have h2 : 5*(bracketHi:ℝ)<3*(bracketDen:ℝ) := by exact_mod_cast bracketGuards.2.2.2
  have l : (1/2:ℝ)<lo := (lt_div_iff₀ rootDenPos).2 (by linarith only [h1])
  have r : hi<(3/5:ℝ) := (div_lt_iff₀ rootDenPos).2 (by linarith only [h2])
  exact ⟨l.trans_le hv.1,hv.2.trans_lt r⟩

private theorem t_bounds {v : ℝ} (hv : v ∈ Icc lo hi) : 4/5 < tVal v ∧ tVal v < 9/10 := by
  have dt : (0:ℝ)<(tDen:ℝ) := by exact_mod_cast scales.2.1
  have a := inside_positive tLow hv tLowSign
  have b := inside_positive tHigh hv tHighSign
  simp only [tLow,tHigh,ev_add,ev_scale,ceval_single,Int.cast_mul,Int.cast_neg,Int.cast_ofNat] at a b
  exact ⟨(lt_div_iff₀ dt).2 (by linarith only [a]),(div_lt_iff₀ dt).2 (by linarith only [b])⟩

private theorem s2_bounds {v : ℝ} (hv : v ∈ Icc lo hi) : 0 < sSq v ∧ sSq v < 1/25 := by
  have ds : (0:ℝ)<(s2Den:ℝ) := by exact_mod_cast scales.2.2.1
  have a := inside_positive s2Num hv sLowSign
  have b := inside_positive sHigh hv sHighSign
  simp only [sHigh,ev_add,ev_scale,ceval_single,Int.cast_neg,Int.cast_ofNat] at b
  exact ⟨div_pos a ds,(div_lt_iff₀ ds).2 (by linarith only [b])⟩

theorem stored_bush_bounds {v : ℝ} (hv : v ∈ Icc lo hi) :
    7873/10000000000 < bushVal v ∧ bushVal v < 7874/10000000000 := by
  have d : (0:ℝ)<(bushDen:ℝ) := by exact_mod_cast scales.2.2.2
  have a := inside_positive bushLow hv bushLowSign
  have b := inside_positive bushHigh hv bushHighSign
  simp only [bushLow,bushHigh,ev_add,ev_scale,ceval_single,Int.cast_mul,Int.cast_neg,
     Int.cast_ofNat] at a b
  exact ⟨(lt_div_iff₀ d).2 (by linarith only [a]),(div_lt_iff₀ d).2 (by linarith only [b])⟩

theorem mesh_real {v : ℝ} (hv : ev v rootPoly=0) :
    ev v basePoly*(sSq v+(tVal v)^2)=ev v sumPoly ∧
    3*ev v basePoly*sSq v*(tVal v)^2=ev v productPoly := by
  have dl : (0:ℝ)<(leading:ℝ) := by exact_mod_cast leadingPos
  have dt : (0:ℝ)<(tDen:ℝ) := by exact_mod_cast scales.2.1
  have ds : (0:ℝ)<(s2Den:ℝ) := by exact_mod_cast scales.2.2.1
  obtain ⟨a,b⟩:=meshIdentities v hv dl.ne'
  simp only [sumNumerator,productNumerator,ev_add,ev_scale,ev_mul,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_ofNat] at a b
  constructor
  · unfold sSq tVal
    field_simp [dt.ne',ds.ne']
    nlinarith only [a]
  · unfold sSq tVal
    field_simp [dt.ne',ds.ne']
    nlinarith only [b]

/-- Native real root for the algebraic literal registers, prior to physical tableau/tree binding. -/
theorem exists_oriented :
    ∃ v s t : ℝ, v ∈ Icc lo hi ∧ ev v rootPoly=0 ∧
      0<s ∧ s<v ∧ v<t ∧ t<1 ∧
      s^2=sSq v ∧ t=tVal v ∧
      ev v basePoly*(s^2+t^2)=ev v sumPoly ∧
      3*ev v basePoly*s^2*t^2=ev v productPoly ∧
      7873/10000000000 < bushVal v ∧ bushVal v < 7874/10000000000 := by
  obtain ⟨v,hv,hp⟩:=root_exists
  have hs:=s2_bounds hv
  have ht:=t_bounds hv
  have hh:=v_bounds hv
  have hroot : (Real.sqrt (sSq v))^2=sSq v := Real.sq_sqrt hs.1.le
  have hspos : 0<Real.sqrt (sSq v) := Real.sqrt_pos.2 hs.1
  have hsmall : Real.sqrt (sSq v)<(1/5:ℝ) := by
    apply (Real.sqrt_lt hs.1.le (by norm_num : (0:ℝ)≤1/5)).2
    norm_num; exact hs.2
  have htv : (tVal v)<1 := ht.2.trans (by norm_num)
  have hsum := mesh_real hp
  refine ⟨v,Real.sqrt (sSq v),tVal v,hv,hp,hspos,?_,?_,htv,hroot,rfl,?_,?_,stored_bush_bounds hv⟩
  · exact hsmall.trans (lt_trans (by norm_num) hh.1)
  · exact hh.2.trans (lt_trans (by norm_num) ht.1)
  · rw [hroot]
    exact hsum.1
  · rw [hroot]
    exact hsum.2

end ERK12Native.Root
#print axioms ERK12Native.Root.exists_oriented
