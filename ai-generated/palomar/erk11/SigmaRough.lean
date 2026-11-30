
module

public import BetaPhysicalPay

@[expose] public section

namespace ERKPhysical.BetaTables
open ClockMesh HeadBasis ERK11HeadNumerators ERKEndpoint
set_option maxRecDepth 19000
set_option maxHeartbeats 130000

noncomputable def roughClock : ℝ := 2*h

private theorem actualRoughError (t : Tree) :
    2*allProfile t 3+allProfile t 4-3*roughClock^(t.order-1)=
      (h/denA)^(t.order-1)*valP W (Eerror t) := by
  have k3 : allProfile t 3=(h/denA)^(t.order-1)*valP W (profileNum t 3) :=
    literalLowProfile t 3 (by decide)
  have k4 : allProfile t 4=(h/denA)^(t.order-1)*valP W (profileNum t 4) :=
    literalLowProfile t 4 (by decide)
  have hscale : (h/denA)*(2*denA)=roughClock := by
    unfold roughClock
    field_simp [denA_NZ]
  have scaled : (h/denA)^(t.order-1)*valP W (power (scale 2 dA) (t.order-1))=
      roughClock^(t.order-1) := by
    rw [val_power,val_scale,show ((2:ℤ):ℝ)=2 by norm_num]
    change (h/denA)^(t.order-1)*(2*denA)^(t.order-1)=_
    rw [←mul_pow,hscale]
  rw [k3,k4,Eerror,val_sub,val_add,val_scale,val_scale,
    show ((2:ℤ):ℝ)=2 by norm_num,show ((3:ℤ):ℝ)=3 by norm_num]
  nlinarith only [scaled]

private theorem roughLeakEq (t : Tree) (ht:t.order≤6) :
    (h/denA)^(t.order-1)*valP W (Eerror t)=rootedLeak t := by
  cases t with
  | leaf=>
    rw [checked_rough _ _ ht (Or.inl (by decide)),mul_zero]
    rfl
  | graft a b=>
    cases a with
    | leaf=>
      have ex : (Tree.graft Tree.leaf b).order-1=b.order := by simp [Tree.order]
      change _ = amplitude b
      by_cases hb : b.order=5
      · rw [ex,amplitude,lowAmplitude,localAmplitude,ite_eq_left hb,hb,eNumerator,div_pow]
        norm_num [pow_succ] <;> ring
      · have paid : (Tree.graft Tree.leaf b).order≤5 := by
          have he := ex
          have h := b.order_pos
          omega
        rw [checked_rough _ _ ht (Or.inl paid),mul_zero]
        unfold amplitude
        rw [lowAmplitude_small b (by omega),mul_zero]
    | graft a a'=>
      have h := checked_rough W (.graft (.graft a a') b) ht (Or.inr rfl)
      rw [h,mul_zero]
      rfl

/-- The two actual rough taps used by sigma share exactly the same
grade-six defect as the eligible stages, with coefficient one. -/
theorem roughBankMode (t : Tree) (ht:t.order≤6) :
    2*allProfile t 3+allProfile t 4=3*roughClock^(t.order-1)+rootedLeak t := by
  have e := actualRoughError t
  rw [roughLeakEq t ht] at e
  linarith only [e]

#print axioms roughBankMode
end ERKPhysical.BetaTables

