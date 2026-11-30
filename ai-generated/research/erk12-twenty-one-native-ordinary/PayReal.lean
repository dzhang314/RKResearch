module

public import LinearSource
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! Bind the small integer head catalogue to the literal signed tail.
The exceptional size-seven unary source and size-six tail cancel as
a single paired read; they are not asserted to vanish separately. -/

@[expose] public section
namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open ERK12Native.HeadReplay
open scoped Matrix

set_option maxHeartbeats 700000
set_option maxRecDepth 15000
variable {v s : ℝ} (r : RootAt v s)

noncomputable def α (t : Tree) : ℝ := (sixA t:ℝ)/(16*(HeadReplay.den t:ℝ))
noncomputable def β (t : Tree) : ℝ := (sixB t:ℝ)/(16*(HeadReplay.den t:ℝ))

theorem rho6 (t : Tree) (ht : t.size=6) (j : Nat) (hj : j<7) :
    rho v s t j=α t*modeCoeff 0 j+β t*modeCoeff 1 j := by
  have h := congrArg (fun n : Int => (n:ℝ)) (HeadReplay.six t ht j hj)
  push_cast at h
  rw [source_real v s t j] at h
  have nz : (16:ℝ)*(HeadReplay.den t:ℝ)≠0 :=
    mul_ne_zero (by norm_num) (headDenNE t)
  unfold α β modeCoeff modes
  calc
    rho v s t j =
      ((sixA t:ℝ)*(atC H0 j:ℝ)+(sixB t:ℝ)*(atC H1 j:ℝ))/(16*(HeadReplay.den t:ℝ)) :=
       (eq_div_iff nz).mpr (by linear_combination h)
    _ = _ := by
      simp only [div_eq_mul_inv,add_mul]
      congr 1 <;> ac_rfl

private theorem shiftLiteral : (List.range 4).all
    (fun k=>(List.range 7).all (fun j=>termShift H0 k j==atC (modes (fourModes k)) j))=true := by
  decide +kernel

theorem mode_shift (k j : Nat) (hk : k<4) (hj : j<7) :
  termShift H0 k j = atC (modes (fourModes k)) j :=
    eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp shiftLiteral k
        (List.mem_range.mpr hk)) j (List.mem_range.mpr hj))

theorem cast_int_sum (n : Nat) (f : Nat→Int) :
    (((List.range n).map f).sum:ℝ) = ∑ j ∈ Finset.range n,(f j:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton,Int.cast_add,Finset.sum_range_succ,ih]

noncomputable def lower4 (cs : List Int) (j : Nat) : ℝ :=
  ∑ k ∈ Finset.range 4,(atC cs k:ℝ)*modeCoeff (fourModes k) j

theorem factorReal (cs : List Int) (j : Nat) (hj : j<7) :
    (factor4 cs j:ℝ)=lower4 cs j := by
  rw [factor4,cast_int_sum]
  unfold lower4
  apply Finset.sum_congr rfl
  intro k hk
  rw [Int.cast_mul,mode_shift k j (Finset.mem_range.mp hk) hj]
  rfl

noncomputable def midRead (f : Nat→ℝ) : ℝ :=
  (∑ j ∈ Finset.range 7,f j*(midWeight j:ℝ))/(midScale:ℝ)

theorem intMid_real (a : Nat→Int) :
    (intMid a:ℝ)=(midScale:ℝ)*midRead (fun j=>(a j:ℝ)) := by
  rw [intMid,cast_int_sum]
  simp only [Int.cast_mul]
  unfold midRead
  have hs : (midScale:ℝ)≠0 := by norm_num [midScale]
  field_simp [hs]

private theorem midLiteral : (List.range 2).all
    (fun k=>(intMid (fun j=>atC (modes k) j)*midDen k)==midScale)=true := by
  decide +kernel

theorem mid_mode (k : Nat) (hk : k<2) : midRead (modeCoeff k)=1/(midDen k:ℝ) := by
  have hg := eq_of_beq (List.all_eq_true.mp midLiteral k (List.mem_range.mpr hk))
  have he := congrArg (fun n : Int=>(n:ℝ)) hg
  have hs : (midScale:ℝ)≠0 := by norm_num [midScale]
  have hd : (midDen k:ℝ)≠0 := by by_cases h : k=0 <;> norm_num [midDen,h]
  rw [Int.cast_mul,intMid_real,show (fun j=>(atC (modes k) j:ℝ))=modeCoeff k by rfl] at he
  exact (eq_div_iff hd).mpr (mul_left_cancel₀ hs (by linear_combination he))

theorem mid_add (a b : Nat→ℝ) :
    midRead (fun j=>a j+b j)=midRead a+midRead b := by
  simp only [midRead,add_mul,Finset.sum_add_distrib,add_div]

theorem mid_scale (a : ℝ) (b : Nat→ℝ) :
    midRead (fun j=>a*b j)=a*midRead b := by
  simp only [midRead,mul_assoc,← Finset.mul_sum,mul_div_assoc]

theorem mid_congr (a b : Nat→ℝ) (h : ∀ j<7, a j=b j) : midRead a=midRead b := by
  unfold midRead
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem mid_ρ6 (t : Tree) (ht : t.size=6) :
    midRead (rho v s t)=α t*(1/(midDen 0:ℝ))+β t*(1/(midDen 1:ℝ)) := by
  rw [mid_congr _ _ (rho6 (v:=v) (s:=s) t ht),mid_add,mid_scale,mid_scale,
    mid_mode 0 (by decide),mid_mode 1 (by decide)]

variable
  (rec : Word→List Recipe)
  (recOK : ∀ w, w.length≤5 → weightedStep memo supports w (rec w)=true)
  (pay : Word→Payments)
  (payOK : ∀ w, w.length≤5 → checkPay memo forms w (pay w)=true)

include r pay payOK in
private theorem kill_four (cs : List Int) (w : Word) (hw : w.length≤4) :
    readCoeff (v:=v) (s:=s) w 7 (lower4 cs)=0 := by
  change readCoeff (v:=v) (s:=s) w 7
    (fun j=>∑ k∈Finset.range 4,(atC cs k:ℝ)*modeCoeff (fourModes k) j)=0
  rw [readTerms]
  apply Finset.sum_eq_zero
  intro k hk
  have hi := Finset.mem_range.mp hk
  have hK : fourModes k<6 := by unfold fourModes; split <;> omega
  rw [readScale,modeBinding r _ _ hK,paid_seven r pay payOK w k hw hi,mul_zero]

include rec recOK pay payOK in
private theorem source_short_actual (t : Tree) (w : Word)
    (h : t.size+w.length≤11) (hw : w.length≤3) :
    (model r).src t w=0 := by
  by_cases ht : t.size≤5
  · simp only [Model.src,Model.src_small _ (early_actual r) _ ht,wt,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero]
  · rw [actual_read r rec recOK t w t.size (by omega) (by omega) le_rfl]
    apply Finset.sum_eq_zero
    intro j hj
    rw [readMonBinding,paid_short r pay payOK w j hw (by have := Finset.mem_range.mp hj; omega),mul_zero]

include rec recOK in
theorem source6_linear (t : Tree) (w : Word) (ht : t.size=6) (hw : w.length≤5) :
    (model r).src t w =
      α t*paidMode (v:=v) (s:=s) w 0+β t*paidMode (v:=v) (s:=s) w 1 := by
  rw [actual_read r rec recOK t w 7 hw (by decide) (by omega),
    readCongr _ _ _ _ (rho6 (v:=v) (s:=s) t ht),readAdd,readScale,readScale,
    modeBinding r _ _ (by decide),modeBinding r _ _ (by decide)]

include rec recOK pay payOK in
private theorem source_six_actual (t : Tree) (w : Word) (ht : t.size=6) (hw : w.length≤5)
    (hp : w.length≤4 ∨ w.head?≠some true) : (model r).src t w=0 := by
  rw [source6_linear r rec recOK t w ht hw,paid_six r pay payOK w 0 hw hp (by decide),
    paid_six r pay payOK w 1 hw hp (by decide),mul_zero,mul_zero,add_zero]

include rec recOK pay payOK in
private theorem source_seven_actual (t : Tree) (w : Word) (ht : t.size=7)
    (hu : ¬UnarySix t) (hw : w.length≤4) : (model r).src t w=0 := by
  have hex : ∀ j<7, (16:ℝ)*(HeadReplay.den t:ℝ)*rho v s t j =
      lower4 (quot4 (HeadReplay.source t)) j := by
    intro j hj
    have h0 := congrArg (fun n : Int=>(n:ℝ)) (HeadReplay.seven t ht hu j hj)
    push_cast at h0
    rw [source_real v s t j,factorReal _ _ hj] at h0
    linear_combination h0
  have hRead := readCongr (v:=v) (s:=s) w 7 _ _ hex
  rw [readScale,kill_four r pay payOK _ w hw,←actual_read r rec recOK t w 7 (by omega)
    (by decide) ht.le] at hRead
  exact (mul_eq_zero.mp hRead).resolve_left
    (mul_ne_zero (by norm_num) (headDenNE t))

theorem projected_real (t : Tree) (j : Nat) :
    (projectedUnary t j:ℝ) =
      (midScale:ℝ)*(HeadReplay.den t:ℝ)*(HeadReplay.den (.join .leaf t):ℝ) *
        (rho v s (.join .leaf t) j-midRead (rho v s t)*modeCoeff 5 j) := by
  have hs : (fun k=>((HeadReplay.source t k):ℝ)) =
      fun k=>(HeadReplay.den t:ℝ)*rho v s t k :=
    funext (source_real v s t)
  simp only [projectedUnary,Int.cast_sub,Int.cast_mul,intMid_real,source_real v s (.join .leaf t) j,
    hs,mid_scale,modeCoeff,modes]
  ring

include rec recOK pay payOK in
private theorem source7_unary_linear (t : Tree) (w : Word) (ht : t.size=6)
    (hw : w.length=4) :
    (model r).src (.join .leaf t) w =
      midRead (rho v s t)*paidMode (v:=v) (s:=s) w 5 := by
  let d := (midScale:ℝ)*(HeadReplay.den t:ℝ)*(HeadReplay.den (.join .leaf t):ℝ)
  have hd : d≠0 := mul_ne_zero
    (mul_ne_zero (by norm_num [midScale]) (headDenNE t)) (headDenNE _)
  have hex : ∀ j<7, (16:ℝ)*d*(rho v s (.join .leaf t) j-midRead (rho v s t)*modeCoeff 5 j) =
      lower4 (quot4 (projectedUnary t)) j := by
    intro j hj
    have h0 := congrArg (fun n : Int=>(n:ℝ)) (HeadReplay.unary t ht j hj)
    push_cast at h0
    rw [factorReal _ _ hj,projected_real] at h0
    unfold d
    linear_combination h0
  have ht' : (Tree.join .leaf t).size≤7 := by simp [SourceBudget.size_join,ht]
  have hRead := readCongr (v:=v) (s:=s) w 7 _ _ hex
  rw [readScale,readSub,readScale,kill_four r pay payOK _ w (by omega),
    modeBinding r _ _ (by decide),←actual_read r rec recOK (.join .leaf t) w 7
      (by omega) (by decide) ht'] at hRead
  exact sub_eq_zero.mp ((mul_eq_zero.mp hRead).resolve_left (mul_ne_zero (by norm_num) hd))

include rec recOK pay payOK in
private theorem source_pair_actual (t : Tree) (w : Word) (ht : t.size=6) (hw : w.length=4) :
    (model r).src (.join .leaf t) w+(model r).src t (primitive w)=0 := by
  rw [source7_unary_linear r rec recOK pay payOK t w ht hw,mid_ρ6 t ht]
  change (α t*(1/(midDen 0:ℝ))+β t*(1/(midDen 1:ℝ)))*paidMode (v:=v) (s:=s) w 5+
    (model r).src t (true::w)=0
  rw [source6_linear r rec recOK t (true::w) ht (by simp; omega)]
  have ha := paid_pair r pay payOK w 0 hw (by decide)
  have hb := paid_pair r pay payOK w 1 hw (by decide)
  linear_combination α t*ha+β t*hb

include rec recOK pay payOK in
theorem actual_payments : (model r).Payments where
  early := early_actual r
  short := source_short_actual r rec recOK pay payOK
  six := source_six_actual r rec recOK pay payOK
  seven := source_seven_actual r rec recOK pay payOK
  pair := source_pair_actual r rec recOK pay payOK
  moments := moments_actual r

end ERK12Native.Attach
#print axioms ERK12Native.Attach.actual_payments
