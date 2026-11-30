module

public import EvenPhysical
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace ERK12Native.Physical
open ERK12Native.Root
open scoped Matrix
set_option maxRecDepth 18000
set_option maxHeartbeats 650000

private theorem knot4_value (v s : ℝ) : knot v s 4=1 := by
  change ((1:ℝ)+v*0+s*0)/1=1
  ring
private theorem knot6_value (v s : ℝ) : knot v s 6=(1+s)/2 := by
  change ((1:ℝ)+v*0+s*(1+v*0))/2=(1+s)/2
  ring
private theorem knot8_value (v s : ℝ) : knot v s 8=(1+v)/2 := by
  change ((1:ℝ)+v*(1+v*0)+s*0)/2=(1+v)/2
  ring
private theorem half_apply (d g : ℝ) (h:d≠0) : (d+g)/(2*d)=(1+g/d)/2 := by
  field_simp [h]
private theorem half_reading (v s : ℝ) (p : List Int) (d : Int) (h : (d:ℝ)≠0) :
    (⟨(ERK12Native.add [d] p, []), (2*d:Int)⟩ : Reading).value v s =
      (1+ev v p/(d:ℝ))/2 := by
  simp only [Reading.value,pairEv,ev_add,Int.cast_mul,Int.cast_ofNat]
  change (((d:ℝ)+v*0)+ev v p+s*0)/(2*(d:ℝ))=_
  simp only [mul_zero,add_zero]
  exact half_apply _ _ h

private theorem knot10_value (v s : ℝ) : knot v s 10=(1+tVal v)/2 := by
  have td : (0:ℝ)<(tDen:ℝ) := by exact_mod_cast scales.2.1
  have hd : (Int.cast (2*tDen:Int):ℝ)≠0 := by
    rw [Int.cast_mul]
    exact mul_ne_zero (show ((2:Int):ℝ)≠0 by norm_num) td.ne'
  exact (Reading.eqSound v s (a:=clk 10)
    (b:=⟨(ERK12Native.add [tDen] tNum,[]),2*tDen⟩)
    (clk_pos 10 (by decide)).ne' hd upperT).trans (half_reading v s tNum tDen td.ne')

private def P6 (q : ℝ) := 1+66*q+495*q^2+924*q^3+495*q^4+66*q^5+q^6
private theorem pairPow (a b : ℝ) (h:a+b=1) : a^12+b^12=P6 ((2*b-1)^2)/2048 := by
  rw [show a=1-b by linarith only [h]]
  unfold P6
  ring


private theorem square_axis (q : ℝ) : (2*((1+q)/2)-1)^2=q^2 := by ring
private def centered (a b c d r s t : ℝ) (n : Nat) :=
  2*(a+b*r^n+c*s^n+d*t^n)
private theorem combined (a b c d r s t : ℝ) :
    a*(P6 1/2048)+b*(P6 r/2048)+c*(P6 s/2048)+d*(P6 t/2048)=
    (centered a b c d r s t 0+66*centered a b c d r s t 1+
      495*centered a b c d r s t 2+924*centered a b c d r s t 3+
      495*centered a b c d r s t 4+66*centered a b c d r s t 5+
      centered a b c d r s t 6)/4096 := by
  unfold P6 centered
  ring
private theorem final_constants (z : ℝ) :
    (13:ℝ)*((1/(2*0+1)+66*(1/(2*1+1))+495*(1/(2*2+1))+
      924*(1/(2*3+1))+495*(1/(2*4+1))+66*(1/(2*5+1))+
      (1/13+4096*z/13))/4096)-1=z := by
  norm_num
  ring

private theorem center_value (v s : ℝ) (n : Nat) :
    centered (mass v s 0) (mass v s 5) (mass v s 7) (mass v s 9)
      (s^2) (v^2) ((tVal v)^2) n = E v s n := rfl

attribute [local irreducible] A b mass knot E tVal bushVal

theorem physical_bush {v s : ℝ} (hv : ev v rootPoly=0) (hs : s^2=sSq v) :
    (13:ℝ)*(b v s ⬝ᵥ (A v s *ᵥ 1)^12)-1 = bushVal v := by
  have h:=paired_sum v s (fun x:ℝ=>x^12)
  obtain ⟨e,q,u,t⟩:=complement_knots v s
  rw [pairPow _ _ e,pairPow _ _ q,pairPow _ _ u,pairPow _ _ t,
    knot4_value,knot6_value,knot8_value,knot10_value] at h
  have e1 : (2*(1:ℝ)-1)^2=1 := by norm_num
  have hf : (b v s ⬝ᵥ (A v s *ᵥ 1)^12) =
      (E v s 0+66*E v s 1+495*E v s 2+924*E v s 3+495*E v s 4+66*E v s 5+E v s 6)/4096 := by
    simp only [dotProduct,Pi.pow_apply]
    rw [e1,square_axis s,square_axis v,square_axis (tVal v)] at h
    have g := combined (mass v s 0) (mass v s 5) (mass v s 7) (mass v s 9)
      (s^2) (v^2) ((tVal v)^2)
    rw [center_value v s 0,center_value v s 1,center_value v s 2,center_value v s 3,
      center_value v s 4,center_value v s 5,center_value v s 6] at g
    exact h.trans g
  rw [hf,E_low hv hs 0 (by decide),E_low hv hs 1 (by decide),
    E_low hv hs 2 (by decide),E_low hv hs 3 (by decide),E_low hv hs 4 (by decide),
    E_low hv hs 5 (by decide),E_top hv hs]
  exact final_constants _

theorem not_order_thirteen {v s : ℝ} (hr : v∈Set.Icc lo hi) (hv : ev v rootPoly=0)
    (hs : s^2=sSq v) : ¬RKResearch.HasOrder 13 (A v s) (b v s) := by
  intro h
  have q:=h.hasQuadratureOrder 12 (by decide)
  change (13:ℝ)*(b v s ⬝ᵥ (A v s *ᵥ 1)^12)=1 at q
  have p:=physical_bush hv hs
  rw [q,sub_self] at p
  have z: (0:ℝ)<bushVal v := (by norm_num : (0:ℝ)<7873/10000000000).trans (stored_bush_bounds hr).1
  exact (ne_of_gt z) p.symm

/-- The actual published literal, conditional on no unproved coefficient input,
    is strict and separates from order thirteen. This theorem does not assert
    full native order twelve. -/
theorem exists_literal_physical :
    ∃ v s : ℝ, (∀ i j,i≤j → A v s i j=0) ∧
      RKResearch.HasOrder 2 (A v s) (b v s) ∧
      ¬RKResearch.HasOrder 13 (A v s) (b v s) := by
  obtain ⟨v,s,t,hv,hp,_,_,_,_,hs,_,_,_,_⟩:=exists_oriented
  exact ⟨v,s,strict v s,ordinary_two v s,not_order_thirteen hv hp hs⟩

end ERK12Native.Physical
#print axioms ERK12Native.Physical.physical_bush
#print axioms ERK12Native.Physical.not_order_thirteen
#print axioms ERK12Native.Physical.exists_literal_physical
