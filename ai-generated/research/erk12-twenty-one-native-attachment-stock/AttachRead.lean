module

public import AttachmentData
public import AttachGuards

@[expose] public section
namespace ERK12Native.Attach
open QuadPacked Lean.Grind
open ERK12Native.Root
attribute [local instance] Lean.Grind.Ring.intCast

structure RootAt {K : Type u} [Field K] (v s : K) : Prop where
  vanishes : ev v rootPoly=0
  square : ev v s2Num=(Int.cast s2Den:K)*s*s
  cast_ne : ∀ n : Int,n≠0 → (Int.cast n:K)≠0

theorem clockId_bound (i : Nat) (hi : i<20) : rawClockId i<11 := by
  unfold rawClockId
  apply Physical.cidBound
  exact of_decide_eq_true (List.all_eq_true.mp RawFold.code_bounds _
    (List.mem_range.mpr (by omega)))

theorem stored_clock_pos (i : Nat) (hi : i<11) : 0<(Physical.clk i).den :=
  of_decide_eq_true (List.all_eq_true.mp Physical.clockDenPos _ (List.mem_range.mpr hi))

theorem stored_power_pos (i k : Nat) (hi : i<11) (hk : k<12) : 0<(powers i k).den :=
  of_decide_eq_true (List.all_eq_true.mp (powersPos i hi) _ (List.mem_range.mpr hk))

theorem tailDenNE (i j : Nat) (hi : i<20) : (tail i j).den≠0 :=
  Int.ne_of_gt (RawFold.raw_den _ (by omega : 9+i<29))

theorem rowSourceNE (i j : Nat) (hi : i<29) : (sourceRow i j).den≠0 :=
  Int.ne_of_gt (RawFold.raw_den _ hi)

private theorem squareDen_ne : s2Den≠0 := Int.ne_of_gt scales.2.2.1

section
variable {K : Type u} [Field K]
variable {v s : K}
variable (R : RootAt v s)
include R

theorem eval_product (a b : Reading) (ha : a.den≠0) (hb : b.den≠0) :
    (product a b).value v s=a.value v s*b.value v s := by
  exact Fmt.mul_value v s s2Den s2Num _ _ R.square
    (R.cast_ne _ squareDen_ne) (R.cast_ne _ ha) (R.cast_ne _ hb)

omit R

theorem product_nonzero (a b : Reading) (ha : a.den≠0) (hb : b.den≠0) :
    (product a b).den≠0 := by
  exact Int.mul_ne_zero (Int.mul_ne_zero squareDen_ne ha) hb

include R

theorem eval_scaled (a : Reading) (m d : Int) (ha:a.den≠0) (hd:d≠0) :
    (scaled a m d).value v s=((Int.cast m:K)/(Int.cast d:K))*a.value v s :=
  Fmt.scale_value v s _ _ _ (R.cast_ne _ hd) (R.cast_ne _ ha)

theorem clock_power (i k : Nat) (hi : i<11) (hk : k<12) :
    (powers i k).value v s=((Physical.clk i).value v s)^k := by
  induction k with
  | zero => rw [powersZero i hi,one_value,Semiring.pow_zero]
  | succ k ih =>
    have hstep := List.all_eq_true.mp (powersStep i hi) k (List.mem_range.mpr (by omega))
    simp only [clockPrimitiveCheck,Bool.and_eq_true] at hstep
    have hp := Int.ne_of_gt (stored_power_pos i k hi (by omega))
    have hc := Int.ne_of_gt (stored_clock_pos i hi)
    have hq := Int.ne_of_gt (stored_power_pos i (k+1) hi hk)
    have h := cell_value v s R.cast_ne _ _ _ R.vanishes
      (product_nonzero _ _ hc hp) hq hstep.2
    rw [eval_product R _ _ hc hp,Fmt.of_value,ih (by omega)] at h
    rw [Semiring.pow_succ]
    grind only

theorem raw_power (i k : Nat) (hi : i<20) (hk : k<12) :
    (powers (rawClockId i) k).value v s=((rawClock i).value v s)^k :=
  clock_power R _ k (clockId_bound i hi) hk

theorem weight_unit (i : Nat) (hi : i<20) :
    (tailWeight i).value v s*(invertWeight i).value v s=1 := by
  have hw := inverse_checked i hi
  simp only [invCheck,Bool.and_eq_true] at hw
  have h1 : (tailWeight i).den≠0 := Int.ne_of_gt RawFold.rawB_den
  have h2 : (invertWeight i).den≠0 := Int.ne_of_gt (of_decide_eq_true hw.1)
  have h := cell_value v s R.cast_ne _ _ _ R.vanishes
    (product_nonzero _ _ h1 h2) (by decide) hw.2
  rw [eval_product R _ _ h1 h2,Fmt.of_value,one_value] at h
  exact h

theorem weight_nonzero (i : Nat) (hi : i<20) : (tailWeight i).value v s≠0 := by
  intro h
  have hu := weight_unit R i hi
  rw [h,Semiring.zero_mul] at hu
  grind only

theorem tail_outside (i j : Nat) (hi:i<20) (hj:j<20) (hj0:j∉(packet i).support) :
    (tail i j).value v s=0 := by
  have hall := packet_checked i hi
  simp only [RowPacket.check,Bool.and_eq_true] at hall
  have hs := (tailSupport_guards i _ hall.1.1).2.2 j hj hj0
  have h := Reading.eqSound v s (R.cast_ne _ (tailDenNE i j hi)) (R.cast_ne _ (by decide)) hs
  simpa only [zero_value] using h

omit R

theorem support_values (i : Nat) (hi : i<20) :
    (packet i).support.Nodup ∧ ∀ j∈(packet i).support,j<20 := by
  have hall := packet_checked i hi
  simp only [RowPacket.check,Bool.and_eq_true] at hall
  have hs := tailSupport_guards i _ hall.1.1
  exact ⟨hs.1,hs.2.1⟩

include R

theorem actual_moment (i k : Nat) (hi : i<20) (hk : k<5) :
    ((packet i).val k).value v s =
      ((rawClock i).value v s)^(k+1)/(Int.cast (Int.ofNat (k+1)):K) -
      (((packet i).support.map fun j=>(tail i j).value v s*((rawClock j).value v s)^k)).sum := by
  have h := packet_checked i hi
  simp only [RowPacket.check,Bool.and_eq_true] at h
  have hc := List.all_eq_true.mp h.1.2 k (List.mem_range.mpr hk)
  let r := (packet i).mCert k
  let a := momentTerms powers i k (packet i).support
  have hcs : (0<((packet i).val k).den) ∧ withSharesOK a r.scale r.den=true ∧
    r.cert.check rootPoly (share r.den (withShares a r.scale)) (Fmt.of ((packet i).val k))=true := by
    simp only [momentCheck,Bool.and_eq_true] at hc
    exact ⟨of_decide_eq_true hc.1.1,hc.1.2,hc.2⟩
  have hd := (shares_guards _ _ _ hcs.2.1).2.1
  have hcell := cell_value v s R.cast_ne _ _ _ R.vanishes hd (Int.ne_of_gt hcs.1) hcs.2.2
  rw [sum_value_from_check v s R.cast_ne _ _ _ hcs.2.1,Fmt.of_value] at hcell
  rw [←hcell]
  unfold a momentTerms
  simp only [List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  have hp := Int.ne_of_gt (stored_power_pos _ _ (clockId_bound i hi) (by omega : k+1<12))
  have hp2 : Int.ofNat (k+1)≠0 := Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [eval_scaled R _ _ _ hp hp2,raw_power R i _ hi (by omega),Ring.intCast_one ]
  have hallneg :
      (((packet i).support.map (fun j =>
          ((product (tail i j) (powers (rawClockId j) k)).scale (-1) 1).value v s)).sum) =
         -(((packet i).support.map fun j =>(tail i j).value v s*((rawClock j).value v s)^k)).sum := by
    have hw : ∀ j∈(packet i).support,
        ((product (tail i j) (powers (rawClockId j) k)).scale (-1) 1).value v s =
         -((tail i j).value v s*((rawClock j).value v s)^k) := by
      intro j hj
      have hs := (support_values i hi).2 j hj
      have hpa := tailDenNE i j hi
      have hpb := Int.ne_of_gt (stored_power_pos _ _ (clockId_bound j hs) (by omega : k<12))
      rw [Fmt.scale_value _ _ _ _ _ (R.cast_ne _ (by decide)) (R.cast_ne _ (product_nonzero _ _ hpa hpb)),
        eval_product R _ _ hpa hpb,raw_power R j k hs (by omega)]
      rw [Ring.intCast_neg,Ring.intCast_one]
      simp [Field.div_eq_mul_inv]
      grind only
    rw [List.map_congr_left hw]
    generalize (packet i).support=xs
    induction xs with
    | nil => change (0:K) = -(0:K); grind only
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      grind only
  rw [hallneg,Field.div_eq_mul_inv]
  grind only

theorem actual_entry (i j : Nat) (hi:i<20) (hj:j<9) :
    (sourceRow (9+i) j).value v s =
      ((List.range 5).map fun k=> ((Int.cast (headD k j):K)/(Int.cast (2:Int):K))*
        ((packet i).val k).value v s).sum := by
  have h := packet_checked i hi
  simp only [RowPacket.check,Bool.and_eq_true] at h
  have hc := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  let r := (packet i).eCert j
  let a := entryTerms (fun _ k=>(packet i).val k) i j
  have hcs : withSharesOK a r.scale r.den=true ∧
    r.cert.check rootPoly (share r.den (withShares a r.scale)) (Fmt.of (sourceRow (9+i) j))=true := by
    simpa only [entryCheck,Bool.and_eq_true] using hc
  have hd := (shares_guards _ _ _ hcs.1).2.1
  have hcell := cell_value v s R.cast_ne _ _ _ R.vanishes hd
    (rowSourceNE (9+i) j (by omega : 9+i<29)) hcs.2
  rw [sum_value_from_check v s R.cast_ne _ _ _ hcs.1,Fmt.of_value] at hcell
  rw [←hcell]
  unfold a entryTerms
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hk' := List.mem_range.mp hk
  have hm := List.all_eq_true.mp h.1.2 k hk
  simp only [momentCheck,Bool.and_eq_true] at hm
  have hp : ((packet i).val k).den≠0 := Int.ne_of_gt (of_decide_eq_true hm.1.1)
  exact eval_scaled R _ _ _ hp (by decide)

end
end ERK12Native.Attach
#print axioms ERK12Native.Attach.actual_entry
#print axioms ERK12Native.Attach.actual_moment
#print axioms ERK12Native.Attach.weight_nonzero
