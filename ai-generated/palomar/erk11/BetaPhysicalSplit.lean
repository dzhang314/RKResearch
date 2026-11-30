
module

public import BetaNodalBridge
public import DecoderSemantics
public import DonorResidualPhysical

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh NativeScalar Donor Finset
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 140000

noncomputable def qβ (r : Fin 3) (m : Nat) (i : Fin 17) : ℝ :=
  if i.val < 14+r.val then v (((BIDs[r.val]!)[m-1]!)[i.val]!) else 0
noncomputable def poolAddrβ (r : Fin 3) (m k : Nat) : ℝ := v (wID r.val m k)
noncomputable def leakAddrβ (m : Nat) : ℝ := v gmIds[m]!

private theorem stageRefGate (r : Fin 3) (m j : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (hj:j < 14+r.val) :
    stageReadShort r.val m j=some (((BIDs[r.val]!)[m-1]!)[j]!) := by
  have g := List.all_eq_true.mp physicalArrangement r.val (List.mem_range.mpr r.isLt)
  have h := List.all_eq_true.mp g (m-1) (List.mem_range.mpr (by omega))
  have e := of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  have h1 : m-1+1=m := by omega
  rwa [h1] at e

private theorem nthZero : Represents (some zeroAddr) (0:ℝ) := by
  rw [←zero_V]
  exact immediate _
private theorem litTwo : Represents (arRef.lit 2 1) (2:ℝ) := by
  simpa [arRef] using literal_rep 2 1

private theorem uHalf (r : Fin 3) (m : Nat) (sg : Bool) :
    Represents
      ((if r.val=0 then earlyHalf else lateHalf) m (some (wID r.val m 7)) sg)
      (poolAddrβ r m 7/2+(if sg then 1 else -1)*(leakAddrβ m/(2*v 6))) := by
  have hM : Represents (some (wID r.val m 7)) (poolAddrβ r m 7) := immediate _
  have hS := immediate 6
  have hg : Represents (some gmIds[m]!) (leakAddrβ m) := immediate _
  have h1 := divRep hg hS
  have h2 := divRep hg (mul_rep litTwo hS)
  have hD := divRep hM litTwo
  by_cases hr : r.val=0
  · rw [ite_eq_left hr]
    cases sg with
    | false=>
      change Represents (divR arRef (subR arRef (some (wID r.val m 7)) _) (arRef.lit 2 1)) _
      have e := divRep (subRep hM h1) litTwo
      convert e using 1; simp only [Bool.false_eq_true,ite_false]; ring
    | true=>
      change Represents (divR arRef (arRef.add (some (wID r.val m 7)) _) (arRef.lit 2 1)) _
      have e := divRep (add_rep hM h1) litTwo
      convert e using 1; simp only [ite_true,one_mul]; ring
  · rw [ite_eq_right hr]
    cases sg with
    | false=>
      change Represents (subR arRef _ _) _
      have e := subRep hD h2
      convert e using 1; simp only [Bool.false_eq_true,ite_false]; ring
    | true=>
      change Represents (arRef.add _ _) _
      have e := add_rep hD h2
      simpa only [ite_true,one_mul] using e

noncomputable def difference (j : Nat) : ℝ :=
  if j=13 then 1 else if j=12 then -1 else 0

theorem qβ_coord (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (i : Fin 17) (hi:i.val<14+r.val) :
    qβ r m i=liftReal (poolAddrβ r m) i.val+
      difference i.val*(leakAddrβ m/(2*v 6)) := by
  have h := stageRefGate r m i.val hm hm' hi
  rw [qβ,ite_eq_left hi]
  have rep : Represents (stageReadShort r.val m i.val)
      (liftReal (poolAddrβ r m) i.val+difference i.val*(leakAddrβ m/(2*v 6))) := by
    by_cases hz : i.val=0
    · simp only [stageReadShort,liftReal,difference,hz,ite_true,Nat.reduceEqDiff,ite_false,
        zero_mul,add_zero]
      exact immediate _
    by_cases hr : i.val < 6
    · have h12 : i.val≠12 := by omega
      have h13 : i.val≠13 := by omega
      simp only [stageReadShort,liftReal,difference,ite_eq_right hz,ite_eq_left hr,
        ite_eq_right h12,ite_eq_right h13,zero_mul,add_zero]
      exact nthZero
    by_cases h12 : i.val=12
    · rw [h12]
      have hE :
          stageReadShort r.val m 12 =
            (if r.val=0 then earlyHalf else lateHalf) m (some (wID r.val m 7)) false := by
        by_cases hr0 : r.val=0 <;> simp [stageReadShort,hr0]
      rw [hE]
      have e : liftReal (poolAddrβ r m) 12+difference 12*(leakAddrβ m/(2*v 6)) =
          poolAddrβ r m 7/2+(-1)*(leakAddrβ m/(2*v 6)) := by
        change (1/2)*poolAddrβ r m 7+(-1)*(leakAddrβ m/(2*v 6))=_
        ring
      rw [e]
      exact uHalf r m false
    by_cases h13 : i.val=13
    · rw [h13]
      have hE :
          stageReadShort r.val m 13 =
            (if r.val=0 then earlyHalf else lateHalf) m (some (wID r.val m 7)) true := by
        by_cases hr0 : r.val=0 <;> simp [stageReadShort,hr0]
      rw [hE]
      have e : liftReal (poolAddrβ r m) 13+difference 13*(leakAddrβ m/(2*v 6)) =
          poolAddrβ r m 7/2+1*(leakAddrβ m/(2*v 6)) := by
        change (1/2)*poolAddrβ r m 7+1*(leakAddrβ m/(2*v 6))=_
        ring
      rw [e]
      exact uHalf r m true
    have ha : ¬(i.val=12∨i.val=13) := not_or.mpr ⟨h12,h13⟩
    have hb : (decide (i.val=12) || decide (i.val=13)) = false := by simp [h12,h13]
    by_cases h14 : 14 ≤ i.val
    · simp only [stageReadShort,liftReal,difference,ite_eq_right hz,ite_eq_right hr,hb,
        Bool.false_eq_true,ite_false,ite_eq_right ha,ite_eq_left h14,ite_eq_right h12,
        ite_eq_right h13,zero_mul,add_zero]
      exact immediate _
    · simp only [stageReadShort,liftReal,difference,ite_eq_right hz,ite_eq_right hr,hb,
        Bool.false_eq_true,ite_false,ite_eq_right ha,ite_eq_right h14,ite_eq_right h12,
        ite_eq_right h13,zero_mul,add_zero]
      exact immediate _
  exact rep _ h

theorem qβ_late (r : Fin 3) (m : Nat) (i : Fin 17) (hi : 14+r.val ≤ i.val) :
    qβ r m i=0 := by simp only [qβ,ite_eq_right (Nat.not_lt.mpr hi)]

theorem qβ_rough (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (i : Fin 17) (hp:0 < i.val) (hl:i.val < 6) :
    qβ r m i=0 := by
  rw [qβ_coord r m hm hm' i (by omega)]
  have h0 : i.val≠0 := by omega
  have h12 : i.val≠12 := by omega
  have h13 : i.val≠13 := by omega
  simp only [liftReal,difference,ite_eq_right h0,ite_eq_left hl,ite_eq_right h12,
    ite_eq_right h13,zero_mul,add_zero]

theorem qβ_old (m : Nat) : qβ 0 m=Donor.q (m-1) := by
  funext i
  simp only [qβ,Donor.q,Donor.oldRead,Donor.qRaw,bankBaseLiteral,show (0:Fin 3).val=0 from rfl,
    Nat.add_zero]

theorem pβ_literal : qβ 2 1=p := by
  funext i
  by_cases hi : i.val < 16
  · have h0 : ((BIDs[2]!)[0]!)[i.val]! =pids[i.val]! :=
      of_decide_eq_true (List.all_eq_true.mp bankFinalLiteral i.val (List.mem_range.mpr hi))
    change (if i.val < 16 then v (((BIDs[2]!)[0]!)[i.val]!) else 0)=v pids[i.val]!
    rw [ite_eq_left hi,h0]
  · have e : i.val=16 := by have := i.isLt;omega
    change (if i.val < 16 then v (((BIDs[2]!)[0]!)[i.val]!) else 0)=v pids[i.val]!
    rw [ite_eq_right hi,e,show pids[16]! = zeroAddr by decide +kernel]
    exact (show v zeroAddr=0 from zero_V).symm

#print axioms qβ_coord
#print axioms pβ_literal
end ERKPhysical.BetaTables

