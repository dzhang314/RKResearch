module

public import ScalarCore

/-! Equality and multiplication for the immutable rational quadratic
registers, with an optional short explicit quotient certificate. -/

@[expose] public section
namespace ERK12Native
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- Proof data for a cleared multiple of the base polynomial. The scalar
does not need to be the leading coefficient or a polynomial denominator. -/
structure RootMultiple where
  scale : Int
  quot : List Int

def RootMultiple.valid (m : RootMultiple) (base lhs rhs : List Int) : Bool :=
  (m.scale != 0) &&
  eqPoly (smul m.scale (add lhs (smul (-1) rhs))) (mul base m.quot)

theorem RootMultiple.sound {K : Type u} [Field K] (v : K)
    (m : RootMultiple) (base lhs rhs : List Int) (hbase : ev v base=0)
    (hscale : (Int.cast m.scale : K) ≠ 0) (h : m.valid base lhs rhs=true) :
    ev v lhs=ev v rhs := by
  simp only [RootMultiple.valid,Bool.and_eq_true] at h
  have hn := ev_eqPoly v h.2
  rw [ev_scale,ev_add,ev_scale,ev_mul,hbase,Semiring.zero_mul] at hn
  have e := congrArg (fun z:K=>(Int.cast m.scale:K)⁻¹*z) hn
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel hscale,Semiring.one_mul,Semiring.mul_zero] at e
  rw [show (Int.cast (-1:Int):K)=-(1:K) by
    rw [Ring.intCast_neg,Ring.intCast_one]] at e
  grind only

def Reading.mulAt (sd : Int) (sq : List Int) (p q : Reading) : Reading :=
  ⟨(add (smul sd (mul p.num.1 q.num.1)) (mul sq (mul p.num.2 q.num.2)),
      smul sd (add (mul p.num.1 q.num.2) (mul p.num.2 q.num.1))),
   sd*p.den*q.den⟩

private theorem cast_mul_ne_zero {K : Type u} [Field K] {a b : K}
    (ha : a≠0) (hb : b≠0) : a*b≠0 := by
  intro h
  have z := congrArg (fun x : K=>a⁻¹*x) h
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel ha,Semiring.one_mul,Semiring.mul_zero] at z
  exact hb z

private theorem mul_inv_comm {K : Type u} [Field K] {a b : K}
    (ha : a≠0) (hb : b≠0) : (a*b)⁻¹=a⁻¹*b⁻¹ := by
  have z := Field.inv_mul_cancel (cast_mul_ne_zero ha hb)
  have za := Field.inv_mul_cancel ha
  have zb := Field.inv_mul_cancel hb
  grind only

theorem Reading.mulAt_sound {K : Type u} [Field K] (v s : K)
    (sd : Int) (sq : List Int) (p q : Reading)
    (hs : ev v sq=(Int.cast sd:K)*s*s)
    (hd : (Int.cast sd:K)≠0) (hp : (Int.cast p.den:K)≠0) (hq : (Int.cast q.den:K)≠0) :
    (p.mulAt sd sq q).value v s=p.value v s*q.value v s := by
  have hdp := cast_mul_ne_zero hd hp
  have hdi := Field.inv_mul_cancel hd
  simp only [Reading.mulAt,Reading.value,pairEv,ev_add,ev_scale,ev_mul,hs,
    Ring.intCast_mul,Field.div_eq_mul_inv,mul_inv_comm hdp hq,mul_inv_comm hd hp]
  grind only

structure PairMultiple where
  even : RootMultiple
  odd : RootMultiple

def PairMultiple.valid (c : PairMultiple) (f : List Int) (a b : Reading) : Bool :=
  c.even.valid f (smul b.den a.num.1) (smul a.den b.num.1) &&
  c.odd.valid f (smul b.den a.num.2) (smul a.den b.num.2)

theorem PairMultiple.sound {K : Type u} [Field K] (v s : K)
    (c : PairMultiple) (f : List Int) (a b : Reading) (hf : ev v f=0)
    (ha : (Int.cast a.den:K)≠0) (hb : (Int.cast b.den:K)≠0)
    (h0 : (Int.cast c.even.scale:K)≠0) (h1 : (Int.cast c.odd.scale:K)≠0)
    (h : c.valid f a b=true) : a.value v s=b.value v s := by
  simp only [PairMultiple.valid,Bool.and_eq_true] at h
  have hw := h
  have z0 := c.even.sound v _ _ _ hf h0 hw.1
  have z1 := c.odd.sound v _ _ _ hf h1 hw.2
  simp only [ev_scale] at z0 z1
  apply frac_of_cross ha hb
  simp only [pairEv]
  grind only

end ERK12Native

#print axioms ERK12Native.RootMultiple.sound
#print axioms ERK12Native.Reading.mulAt_sound
#print axioms ERK12Native.PairMultiple.sound
