module

public import AttachRead
public import MemoData
public import FormsData
public import RawScalarData

@[expose] public section
namespace ERK12Native.Attach
open Lean.Grind QuadPacked SourceBudget
open ERK12Native.Root
attribute [local instance] Lean.Grind.Ring.intCast
noncomputable section

theorem split_length (w : Word) : (splitClock w).1+(splitClock w).2.length=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [splitClock,List.length_cons]
    · omega
    · exact Nat.zero_add _

theorem split_nonfalse (w : Word) : (splitClock w).2.head?≠some false := by
  induction w with
  | nil => simp [splitClock]
  | cons b w ih =>
    cases b <;> simp [splitClock,ih]

theorem memo_ne (w : Word) (i : Nat) (hw : w.length≤6) (hi : i<20)
    (hn : w.head?≠some false) : (memo w i).den≠0 := by
  cases w with
  | nil => exact Int.ne_of_gt RawFold.rawB_den
  | cons b w =>
    cases b with
    | false => exact False.elim (hn rfl)
    | true =>
      have hl : w.length≤5 := by simp only [List.length_cons] at hw; omega
      exact Int.ne_of_gt (of_decide_eq_true
        (List.all_eq_true.mp (memoPositive w hl) i (List.mem_range.mpr hi)))

theorem weightedFmt_ne (w : Word) (i : Nat) (hw : w.length≤6) (hi : i<20) :
    (weightedFmt memo w i).den≠0 := by
  have hs := split_length w
  have hm := memo_ne (splitClock w).2 i (by omega) hi (split_nonfalse w)
  by_cases hz : (splitClock w).1=0
  · simpa only [weightedFmt,hz,ite_true,Fmt.of] using hm
  · simp only [weightedFmt,ite_eq_right hz]
    exact product_nonzero _ _
      (Int.ne_of_gt (stored_power_pos _ _ (clockId_bound i hi) (by omega))) hm

theorem col_ok (j : Nat) (hj : j<20) :
    (supports j).Nodup ∧ (∀ i∈supports j,i<20) ∧
    ∀ i<20,i∉supports j → (tail i j).eqCheck zeroRead=true := by
  have h := List.all_eq_true.mp supportsCheck j (List.mem_range.mpr hj)
  simp only [colChecked,Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1,?_,?_⟩
  · intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp h.1.2 i hi)
  · intro i hi hx
    have hv := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
    have hz : (supports j).contains i≠true := fun a=>hx (List.contains_iff_mem.mp a)
    simp only [hz] at hv
    exact hv

theorem form_guards (k i : Nat) (f : Bool) (hk : k<6) (hi : i<11) :
    checkRec (modeTerms k i f) (forms k i f) (formsCert k i f)=true := by
  exact List.all_eq_true.mp (List.all_eq_true.mp (forms_checked i hi) k
    (List.mem_range.mpr hk)) f (by cases f <;> simp)

theorem rec_guards (ts : List Fmt) (v : Reading) (r : Recipe) (h : checkRec ts v r=true) :
    v.den≠0 ∧ withSharesOK ts r.scale r.den=true ∧
      r.cert.check rootPoly (share r.den (withShares ts r.scale)) (Fmt.of v)=true := by
  simp only [checkRec,Bool.and_eq_true] at h
  exact ⟨Int.ne_of_gt (of_decide_eq_true h.1.1),h.1.2,h.2⟩

theorem form_ne (k i : Nat) (f : Bool) (hk : k<6) (hi : i<11) :
    (forms k i f).den≠0 := (rec_guards _ _ _ (form_guards k i f hk hi)).1

section
variable {K : Type u} [Field K] {v s : K}
variable (R : RootAt v s)
include R

theorem rec_value (ts : List Fmt) (a : Reading) (p : Recipe) (h : checkRec ts a p=true) :
    (ts.map fun x=>x.value v s).sum=a.value v s := by
  obtain ⟨ha,hs,hcert⟩ := rec_guards _ _ _ h
  have hsum := (shares_guards _ _ _ hs).2.1
  have hx := cell_value v s R.cast_ne _ _ _ R.vanishes hsum ha hcert
  rw [sum_value_from_check v s R.cast_ne _ _ _ hs,Fmt.of_value] at hx
  exact hx

theorem prodFmt_value (a b : Fmt) (ha : a.den≠0) (hb : b.den≠0) :
    (prodFmt a b).value v s=a.value v s*b.value v s := by
  have hs : s2Den≠0 := Int.ne_of_gt scales.2.2.1
  exact Fmt.mul_value v s s2Den s2Num a b R.square
    (R.cast_ne _ hs) (R.cast_ne _ ha) (R.cast_ne _ hb)

omit R
def Qval (w : Word) (i : Nat) : K := (weightedFmt memo w i).value v s

@[simp] theorem q_initial (i : Nat) :
    Qval (v:=v) (s:=s) [] i = (tailWeight i).value v s := rfl

@[simp] theorem q_leading (w : Word) (i : Nat) :
    Qval (v:=v) (s:=s) (true::w) i=(memo (true::w) i).value v s := rfl

include R

theorem q_expanded (w : Word) (i : Nat) (hw : w.length≤6) (hi : i<20) :
    Qval (v:=v) (s:=s) w i =
    ((rawClock i).value v s)^(splitClock w).1 * (memo (splitClock w).2 i).value v s := by
  have ht := split_length w
  have hm := memo_ne (splitClock w).2 i (by omega) hi (split_nonfalse w)
  by_cases hz : (splitClock w).1=0
  · simp only [Qval,weightedFmt,hz,ite_true,Fmt.of_value,Semiring.pow_zero,Semiring.one_mul]
  · simp only [Qval,weightedFmt,ite_eq_right hz]
    have hd := Int.ne_of_gt
        (stored_power_pos _ _ (clockId_bound i hi) (by omega : (splitClock w).1<12))
    rw [eval_product R _ _ hd hm,raw_power R _ _ hi (by omega)]

theorem q_clock (w : Word) (i : Nat) (hw : w.length<6) (hi : i<20) :
    Qval (v:=v) (s:=s) (false::w) i = (rawClock i).value v s*Qval (v:=v) (s:=s) w i := by
  rw [q_expanded R _ _ (by simp; omega) hi,q_expanded R _ _ (by omega) hi]
  simp only [splitClock,Semiring.pow_succ]
  grind only

theorem col_tail_zero (i j : Nat) (hi : i<20) (hj : j<20) (hn : i∉supports j) :
    (tail i j).value v s=0 := by
  have hg := (col_ok j hj).2.2 i hi hn
  have hx := Reading.eqSound v s (R.cast_ne _ (tailDenNE i j hi)) (R.cast_ne _ (by decide)) hg
  exact hx.trans (zero_value v s)

theorem q_primitive (w : Word) (j : Nat) (hw : w.length≤5) (hj : j<20)
    (receipts : List Recipe) (checked : weightedStep memo supports w receipts=true) :
    Qval (v:=v) (s:=s) (true::w) j =
      ((supports j).map fun i=>(tail i j).value v s*Qval (v:=v) (s:=s) w i).sum := by
  have hg := List.all_eq_true.mp checked j (List.mem_range.mpr hj)
  have hx := rec_value R _ _ _ hg
  rw [q_leading,←hx]
  unfold lTerms
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  have ht := (col_ok j hj).2.1 i hi
  have hd := tailDenNE i j ht
  have hq := weightedFmt_ne w i (by omega) ht
  rw [prodFmt_value R _ _ hd hq,Fmt.of_value]
  rfl

theorem mode_forms (k i : Nat) (f : Bool) (hk : k<6) (hi : i<11) :
    (forms k i f).value v s = ((List.range 7).map fun j=>
      let a : K := Int.cast (HeadReplay.atC (modes k) j)
      let x := (Physical.clk i).value v s
      if f then a/(Int.cast (Int.ofNat (j+1)):K)*x^(j+1) else a*x^j).sum := by
  have hg := rec_value R _ _ _ (form_guards k i f hk hi)
  rw [←hg]
  unfold modeTerms
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hb := List.mem_range.mp hj
  cases f with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have hp := Int.ne_of_gt (stored_power_pos _ _ hi (by omega : j<12))
    rw [eval_scaled R _ _ _ hp (by decide),clock_power R _ _ hi (by omega),Ring.intCast_one]
    simp only [Field.div_eq_mul_inv, Field.inv_one, Semiring.mul_one]
  | true =>
    simp only [ite_true]
    have hp := Int.ne_of_gt (stored_power_pos _ _ hi (by omega : j+1<12))
    have hz : Int.ofNat (j+1)≠0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [eval_scaled R _ _ _ hp hz]
    rw [clock_power R _ _ hi (by omega)]

theorem scalar_raw (k : Nat) (hk : k<12) :
    ((List.range 20).map fun i=>(tailWeight i).value v s*((rawClock i).value v s)^k).sum
      = (1:K)/(Int.cast (Int.ofNat (k+1)):K) := by
  have h := List.all_eq_true.mp scalar_checked _ (List.mem_range.mpr hk)
  have hc := rec_value R _ _ _ h
  unfold scalarTerms at hc
  simp only [List.map_map,Function.comp_def] at hc
  have hx : ∀ i∈List.range 20,
      (product (tailWeight i) (powers (rawClockId i) k)).value v s =
       (tailWeight i).value v s*((rawClock i).value v s)^k := by
    intro i hi
    have hi0 := List.mem_range.mp hi
    have hn : (tailWeight i).den≠0 := Int.ne_of_gt RawFold.rawB_den
    have hm := Int.ne_of_gt (stored_power_pos _ _ (clockId_bound i hi0) hk)
    rw [eval_product R _ _ hn hm,raw_power R _ _ hi0 hk]
  rw [List.map_congr_left hx] at hc
  rw [hc]
  simp [scalarWant,Reading.value,pairEv,ev,Ring.intCast_one,Semiring.mul_zero,
    Semiring.add_zero]

end
end
end ERK12Native.Attach

#print axioms ERK12Native.Attach.q_primitive
#print axioms ERK12Native.Attach.mode_forms
#print axioms ERK12Native.Attach.scalar_raw
