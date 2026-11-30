module

public import Physical
public import MomentData
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ERK12Native.Physical
open ERK12Native.Root
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 650000

private theorem den_pos_from {n k : Nat} {f : Nat→RatPoly}
    (h : (List.range n).all (fun j=>decide (0<(f j).den))=true) (hk : k<n) :
    (0:ℝ)<((f k).den:ℝ) := by
  exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk)) :
    (0:Int)<(f k).den)
private theorem leading_ne : ((rootPoly.getLastD 0):ℝ)≠0 := by
  rw [leadingIdentity]
  have h : (0:ℝ)<(leading:ℝ) := by exact_mod_cast leadingPos
  exact h.ne'
private theorem value_one (v : ℝ) : (⟨[1],1⟩ : RatPoly).value v=1 := by
  change ((1:ℝ)+v*0)/1=1
  ring
private theorem posMul {p q : RatPoly}
    (a : (0:ℝ)<(p.den:ℝ)) (b : (0:ℝ)<(q.den:ℝ)) :
    (0:ℝ)<((p.mul q).den:ℝ) := by simpa only [RatPoly.mul,Int.cast_mul] using mul_pos a b
private theorem posAdd {p q : RatPoly}
    (a : (0:ℝ)<(p.den:ℝ)) (b : (0:ℝ)<(q.den:ℝ)) :
    (0:ℝ)<((p.add q).den:ℝ) := by simpa only [RatPoly.add,Int.cast_mul] using mul_pos a b
private theorem pow_values {v : ℝ} (hv : ev v rootPoly=0) {p : Nat→RatPoly}
    (h0 : p 0=⟨[1],1⟩) (pos : (List.range 7).all (fun j=>decide (0<(p j).den))=true)
    (step : ∀ j<6, ((p j).mul (p 1)).eqAt rootPoly (p (j+1))=true)
    (j : Nat) (hj : j<7) : (p j).value v=((p 1).value v)^j := by
  induction j with
  | zero => rw [h0,value_one,pow_zero]
  | succ j ih =>
    have p1 := den_pos_from pos (k:=1) (by decide)
    have p2 := den_pos_from pos (k:=j) (by omega)
    have p3 := den_pos_from pos hj
    have ex := RatPoly.eqAt_sound v hv leading_ne (posMul p2 p1).ne' p3.ne' (step j (by omega))
    rw [RatPoly.mul_value _ _ _ p2.ne' p1.ne',ih (by omega)] at ex
    rw [←ex,pow_succ]

private theorem s_base (v : ℝ) : (sPower 1).value v=sSq v := rfl
private theorem v_base (v : ℝ) : (vPower 1).value v=v^2 := by
  change ((0:ℝ)+v*(0+v*(1+v*0)))/1=v^2
  ring
private theorem t_base {v : ℝ} (hv : ev v rootPoly=0) : (tPower 1).value v=(tVal v)^2 := by
  have a : (0:ℝ)<(tOriginal.den:ℝ) := by
    change (0:ℝ)<(tDen:ℝ)
    exact_mod_cast scales.2.1
  have b:=den_pos_from tPowerPositive (k:=1) (by decide)
  have h:=RatPoly.eqAt_sound v hv leading_ne (posMul a a).ne' b.ne' tFirst
  rw [RatPoly.mul_value _ _ _ a.ne' a.ne'] at h
  change tVal v*tVal v=(tPower 1).value v at h
  rw [←h,pow_two]

private theorem massValue (v s : ℝ) (k : Nat) (p : Reading) (h : (group k).eqCheck p=true)
    (hp : (p.den:ℝ)≠0) (z : p.num.2=[]) :
    mass v s k=(⟨p.num.1,p.den⟩ : RatPoly).value v := by
  change (group k).value v s=_
  rw [Reading.eqSound v s weights_den hp h]
  simp only [Reading.value,RatPoly.value,pairEv,z,ev,mul_zero,add_zero]

private theorem masses (v s : ℝ) :
    mass v s 0=(baseMass 0).value v ∧ mass v s 5=(baseMass 1).value v ∧
    mass v s 7=(baseMass 2).value v ∧ mass v s 9=(baseMass 3).value v := by
  exact ⟨
    massValue _ _ _ _ pairMass0_ok (den_pos_from baseMassPositive (k:=0) (by decide)).ne' massSecondZero.1,
    massValue _ _ _ _ pairMass1_ok (den_pos_from baseMassPositive (k:=1) (by decide)).ne' massSecondZero.2.1,
    massValue _ _ _ _ pairMass2_ok (den_pos_from baseMassPositive (k:=2) (by decide)).ne' massSecondZero.2.2.1,
    massValue _ _ _ _ pairMass3_ok (den_pos_from baseMassPositive (k:=3) (by decide)).ne' massSecondZero.2.2.2⟩

noncomputable def E (v s : ℝ) (n : Nat) : ℝ :=
  2*(mass v s 0+mass v s 5*(s^2)^n+mass v s 7*(v^2)^n+mass v s 9*((tVal v)^2)^n)

theorem even_eval {v s : ℝ} (hv : ev v rootPoly=0) (hs : s^2=sSq v)
    (j : Nat) (hj : j<7) : E v s j=(evenExpected j).value v := by
  have p0 := den_pos_from baseMassPositive (k:=0) (by decide)
  have p1 := den_pos_from baseMassPositive (k:=1) (by decide)
  have p2 := den_pos_from baseMassPositive (k:=2) (by decide)
  have p3 := den_pos_from baseMassPositive (k:=3) (by decide)
  have q1 := den_pos_from sPowerPositive hj
  have q2 := den_pos_from vPowerPositive hj
  have q3 := den_pos_from tPowerPositive hj
  have q01 := posAdd p0 (posMul p1 q1)
  have q012 := posAdd q01 (posMul p2 q2)
  have d1 : (0:ℝ)<((evenRaw j).den:ℝ) := posAdd q012 (posMul p3 q3)
  have d2:=den_pos_from evenExpectedPositive hj
  have h := RatPoly.eqAt_sound v hv leading_ne d1.ne' d2.ne' (evenCert j hj)
  unfold evenRaw at h
  rw [RatPoly.scale_value,
    RatPoly.add_value _ _ _ q012.ne' (posMul p3 q3).ne',
    RatPoly.add_value _ _ _ q01.ne' (posMul p2 q2).ne',
    RatPoly.add_value _ _ _ p0.ne' (posMul p1 q1).ne',
    RatPoly.mul_value _ _ _ p1.ne' q1.ne',
    RatPoly.mul_value _ _ _ p2.ne' q2.ne',
    RatPoly.mul_value _ _ _ p3.ne' q3.ne'] at h
  rw [pow_values hv sPowerOne sPowerPositive sPowerStep j hj,
    pow_values hv vPowerOne vPowerPositive vPowerStep j hj,
    pow_values hv tPowerOne tPowerPositive tPowerStep j hj,
    s_base,←hs,v_base,t_base hv] at h
  obtain ⟨a,b,c,d⟩:=masses v s
  simpa only [E,a,b,c,d,Int.cast_ofNat] using h


theorem E_low {v s : ℝ} (hv : ev v rootPoly=0) (hs : s^2=sSq v)
    (j : Nat) (h : j<6) : E v s j=1/(2*(j:ℝ)+1) := by
  rw [even_eval hv hs j (by omega)]
  have f : (evenExpected j).value v = ev v [1] / (((2*j+1:Nat):Int):ℝ) := by
    unfold evenExpected
    rw [ite_eq_left h]
    rfl
  rw [f,Int.cast_natCast,Nat.cast_add,Nat.cast_mul]
  change ((1:ℝ)+v*0)/(2*(j:ℝ)+1)=1/(2*(j:ℝ)+1)
  rw [mul_zero,add_zero]
private theorem shifted_value (d g : ℝ) (h : d≠0) :
    (d+4096*g)/(13*d)=1/13+4096*(g/d)/13 := by
  field_simp [h]
theorem E_top {v s : ℝ} (hv : ev v rootPoly=0) (hs : s^2=sSq v) :
    E v s 6=1/13+4096*bushVal v/13 := by
  rw [even_eval hv hs 6 (by decide)]
  have d : (0:ℝ)<(bushDen:ℝ) := by exact_mod_cast scales.2.2.2
  have h : (evenExpected 6).value v =
      ev v (ERK12Native.add [bushDen] (smul 4096 bushNum)) / (Int.cast (Int.mul 13 bushDen):ℝ) := rfl
  have hmul := Int.cast_mul (α:=ℝ) (13:Int) bushDen
  change (Int.cast (Int.mul 13 bushDen):ℝ)=((13:Int):ℝ)*(bushDen:ℝ) at hmul
  rw [h,ev_add,ev_scale,hmul]
  change (((bushDen:ℝ)+v*0)+4096*ev v bushNum)/(13*(bushDen:ℝ))=_
  rw [mul_zero,add_zero]
  exact shifted_value _ _ d.ne'


end ERK12Native.Physical
#print axioms ERK12Native.Physical.even_eval
#print axioms ERK12Native.Physical.E_top
