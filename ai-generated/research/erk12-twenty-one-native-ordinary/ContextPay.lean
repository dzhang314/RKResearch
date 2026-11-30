module

public import ContextRead

@[expose] public section
namespace ERK12Native.Attach
open Lean.Grind QuadPacked SourceBudget
open ERK12Native.Root
attribute [local instance] Lean.Grind.Ring.intCast
noncomputable section

variable {K : Type u} [Field K] {v s : K}

def X (i : Nat) : K := (rawClock i).value v s

def P (k : Nat) (i : Nat) (primitive : Bool) : K :=
  (forms k (rawClockId i) primitive).value v s

def paidMonomial (w : Word) (j : Nat) : K :=
    ((List.range 20).map fun i => Qval (v:=v) (s:=s) (true::w) i * (X (v:=v) (s:=s) i)^j).sum -
    ((List.range 20).map fun i => Qval (v:=v) (s:=s) w i *
       ((X (v:=v) (s:=s) i)^(j+1)/(Int.cast (Int.ofNat (j+1)):K))).sum

def paidMode (w : Word) (k : Nat) : K :=
    ((List.range 20).map fun i => Qval (v:=v) (s:=s) (true::w) i*P (v:=v) (s:=s) k i false).sum -
    ((List.range 20).map fun i => Qval (v:=v) (s:=s) w i*P (v:=v) (s:=s) k i true).sum

theorem list_sum_scale {A : Type uA} (xs : List A) (f : A→K) (a : K) :
    (xs.map (fun i => a*f i)).sum = a*(xs.map f).sum := by
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem list_sum_neg {A : Type uA} (xs : List A) (f : A→K) :
    (xs.map (fun i => -(f i))).sum = -(xs.map f).sum := by
  induction xs with
  | nil => change (0:K)=-(0:K); grind only
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind only

theorem list_sum_append (a b : List K) : (a++b).sum=a.sum+b.sum := by
  induction a with
  | nil => simp only [List.nil_append,List.sum_nil]; grind only
  | cons x a ih =>
    simp only [List.cons_append,List.sum_cons,ih,Semiring.add_assoc]

variable (R : RootAt v s)
include R

theorem shortValue (w : Word) (j : Nat) (hw : w.length≤3) (hj : j<11) :
    ((sourceShort memo w j).map (fun x=>x.value v s)).sum = paidMonomial (v:=v) (s:=s) w j := by
  unfold sourceShort paidMonomial
  rw [List.map_append,list_sum_append]
  simp only [List.map_map,Function.comp_def]
  have hleft : ∀ i∈List.range 20,
      (product (memo (true::w) i) (powers (rawClockId i) j)).value v s =
      Qval (v:=v) (s:=s) (true::w) i * (X (v:=v) (s:=s) i)^j := by
    intro i hi
    have h := List.mem_range.mp hi
    rw [eval_product R _ _ (memo_ne _ _ (by simp; omega) h (by intro hz; cases hz))
      (Int.ne_of_gt (stored_power_pos _ _ (clockId_bound i h) (by omega))),
      raw_power R _ _ h (by omega)]
    rfl
  have hright : ∀ i∈List.range 20,
      ((prodFmt (weightedFmt memo w i) (Fmt.of (powers (rawClockId i) (j+1)))).scale (-1)
        (Int.ofNat (j+1))).value v s =
      -(Qval (v:=v) (s:=s) w i *
        ((X (v:=v) (s:=s) i)^(j+1)/(Int.cast (Int.ofNat (j+1)):K))) := by
    intro i hi
    have h := List.mem_range.mp hi
    have h1 := weightedFmt_ne w i (by omega) h
    have h2 := Int.ne_of_gt (stored_power_pos _ _ (clockId_bound i h) (by omega : j+1<12))
    have hd : (prodFmt (weightedFmt memo w i) (Fmt.of (powers (rawClockId i) (j+1)))).den≠0 :=
      Int.mul_ne_zero (Int.mul_ne_zero (Int.ne_of_gt scales.2.2.1) h1) h2
    have hz : Int.ofNat (j+1)≠0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [Fmt.scale_value _ _ _ _ _ (R.cast_ne _ hz)
      (R.cast_ne _ hd),prodFmt_value R _ _ h1 h2,Fmt.of_value,
      raw_power R _ _ h (by omega),Ring.intCast_neg,Ring.intCast_one]
    unfold X Qval
    simp only [Field.div_eq_mul_inv]
    grind only
  rw [List.map_congr_left hleft,List.map_congr_left hright,list_sum_neg]
  grind only

omit R in
theorem modeDenNE (k i : Nat) (f : Bool) (hk : k<6) (hi : i<20) :
    (forms k (rawClockId i) f).den≠0 := form_ne _ _ _ hk (clockId_bound i hi)

theorem modeValue (w : Word) (k : Nat) (hw : w.length≤5) (hk : k<6) :
    ((sourceMode memo forms w k).map (fun x=>x.value v s)).sum = paidMode (v:=v) (s:=s) w k := by
  unfold sourceMode paidMode
  rw [List.map_append,list_sum_append]
  simp only [List.map_map,Function.comp_def]
  have hleft : ∀ i∈List.range 20,
      (product (memo (true::w) i) (forms k (rawClockId i) false)).value v s =
      Qval (v:=v) (s:=s) (true::w) i * P (v:=v) (s:=s) k i false := by
    intro i hi
    have h := List.mem_range.mp hi
    rw [eval_product R _ _ (memo_ne _ _ (by simp; omega) h (by intro hz; cases hz))
      (modeDenNE _ _ _ hk h)]
    rfl
  have hright : ∀ i∈List.range 20,
      ((prodFmt (weightedFmt memo w i) (Fmt.of (forms k (rawClockId i) true))).scale (-1) 1).value v s =
      -(Qval (v:=v) (s:=s) w i * P (v:=v) (s:=s) k i true) := by
    intro i hi
    have h := List.mem_range.mp hi
    have h1 := weightedFmt_ne w i (by omega) h
    have h2 := modeDenNE k i true hk h
    have hd : (prodFmt (weightedFmt memo w i) (Fmt.of (forms k (rawClockId i) true))).den≠0 :=
      Int.mul_ne_zero (Int.mul_ne_zero (Int.ne_of_gt scales.2.2.1) h1) h2
    rw [Fmt.scale_value _ _ _ _ _ (R.cast_ne _ (by decide)) (R.cast_ne _ hd),
      prodFmt_value R _ _ h1 h2,Fmt.of_value,Ring.intCast_neg,Ring.intCast_one]
    unfold P Qval
    simp only [Field.div_eq_mul_inv]
    grind only
  rw [List.map_congr_left hleft,List.map_congr_left hright,list_sum_neg]
  grind only

omit R in
theorem sourceModeNE (w : Word) (k : Nat) (hw : w.length≤5) (hk : k<6) :
    ∀ f∈sourceMode memo forms w k, f.den≠0 := by
  intro f hf
  simp only [sourceMode,List.mem_append,List.mem_map] at hf
  rcases hf with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · have h := List.mem_range.mp hi
    exact product_nonzero _ _ (memo_ne _ _ (by simp; omega) h (by intro hz; cases hz)) (modeDenNE _ _ _ hk h)
  · have h := List.mem_range.mp hi
    exact Int.mul_ne_zero (by decide) <| Int.mul_ne_zero
      (Int.mul_ne_zero (Int.ne_of_gt scales.2.2.1) (weightedFmt_ne _ _ (by omega) h))
      (modeDenNE _ _ _ hk h)

theorem pairValue (w : Word) (k : Nat) (hw : w.length=4) (hk : k<2) :
    ((sourcePair memo forms w k).map (fun x=>x.value v s)).sum =
      paidMode (v:=v) (s:=s) (true::w) k +
        (1/(Int.cast (midDen k):K))*paidMode (v:=v) (s:=s) w 5 := by
  rw [sourcePair,List.map_append,list_sum_append,
    modeValue R _ _ (by simp; omega) (by omega)]
  simp only [List.map_map,Function.comp_def]
  have hd : midDen k≠0 := by unfold midDen; split <;> decide
  have h : ∀ f ∈ sourceMode memo forms w 5,
      (f.scale 1 (midDen k)).value v s = (1/(Int.cast (midDen k):K))*f.value v s := by
    intro f hf
    rw [Fmt.scale_value _ _ _ _ _ (R.cast_ne _ hd)
      (R.cast_ne _ (sourceModeNE _ _ (by omega) (by decide) f hf)),Ring.intCast_one]
  rw [List.map_congr_left h,list_sum_scale,modeValue R _ _ (by omega) (by decide)]

variable (receipt : Word→Payments)
    (receiptOK : ∀ w, w.length≤5 → checkPay memo forms w (receipt w)=true)
include receiptOK

theorem paid_short (w : Word) (j : Nat) (hw : w.length≤3) (hj : j<11-w.length) :
    paidMonomial (v:=v) (s:=s) w j = 0 := by
  have h := receiptOK w (by omega)
  simp only [checkPay,Bool.and_eq_true] at h
  have h0 := h.1.1.1
  rw [ite_eq_left hw] at h0
  have hh := rec_value R _ _ _ (List.all_eq_true.mp h0 j (List.mem_range.mpr hj))
  rw [shortValue R _ _ hw (by omega),zero_value] at hh
  exact hh

theorem paid_six (w : Word) (k : Nat) (hw : w.length≤5)
    (hp : w.length≤4 ∨ w.head?≠some true) (hk : k<2) :
    paidMode (v:=v) (s:=s) w k = 0 := by
  have h := receiptOK w hw
  simp only [checkPay,Bool.and_eq_true] at h
  have h0 := h.1.1.2
  rw [ite_eq_left hp] at h0
  have hh := rec_value R _ _ _ (List.all_eq_true.mp h0 k (List.mem_range.mpr hk))
  rw [modeValue R _ _ hw (by omega),zero_value] at hh
  exact hh

theorem paid_seven (w : Word) (k : Nat) (hw : w.length≤4) (hk : k<4) :
    paidMode (v:=v) (s:=s) w (fourModes k) = 0 := by
  have h := receiptOK w (by omega)
  simp only [checkPay,Bool.and_eq_true] at h
  have h0 := h.1.2
  rw [ite_eq_left hw] at h0
  have hK : fourModes k<6 := by unfold fourModes; split <;> omega
  have hh := rec_value R _ _ _ (List.all_eq_true.mp h0 k (List.mem_range.mpr hk))
  rw [modeValue R _ _ (by omega) hK,zero_value] at hh
  exact hh

theorem paid_pair (w : Word) (k : Nat) (hw : w.length=4) (hk : k<2) :
    paidMode (v:=v) (s:=s) (true::w) k +
      (1/(Int.cast (midDen k):K))*paidMode (v:=v) (s:=s) w 5 = 0 := by
  have h := receiptOK w (by omega)
  simp only [checkPay,Bool.and_eq_true] at h
  have h0 := h.2
  rw [ite_eq_left hw] at h0
  have hh := rec_value R _ _ _ (List.all_eq_true.mp h0 k (List.mem_range.mpr hk))
  rw [pairValue R _ _ hw hk,zero_value] at hh
  exact hh

end
end ERK12Native.Attach
#print axioms ERK12Native.Attach.paid_short
#print axioms ERK12Native.Attach.paid_six
#print axioms ERK12Native.Attach.paid_seven
#print axioms ERK12Native.Attach.paid_pair
