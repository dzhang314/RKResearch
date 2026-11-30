module

public import LiteralCore

@[expose] public section
namespace ERK12Native
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast
structure RatPoly where
  num : List Int
  den : Int
  deriving Inhabited
def RatPoly.value {K : Type u} [Field K] (v : K) (p : RatPoly) : K :=
  ev v p.num / (Int.cast p.den : K)
def RatPoly.add (p q : RatPoly) : RatPoly :=
  ⟨ERK12Native.add (smul q.den p.num) (smul p.den q.num),p.den*q.den⟩
def RatPoly.mul (p q : RatPoly) : RatPoly :=
  ⟨ERK12Native.mul p.num q.num,p.den*q.den⟩
def RatPoly.scale (a : Int) (p : RatPoly) : RatPoly := ⟨smul a p.num,p.den⟩
def RatPoly.eqAt (f : List Int) (p q : RatPoly) : Bool :=
  check f (ERK12Native.add (smul q.den p.num) (smul (-p.den) q.num))

theorem frac_of_cross {K : Type u} [Field K] {a b u v : K}
    (hu : u≠0) (hv : v≠0) (he : v*a=u*b) : a/u=b/v := by
  have h1 := Field.inv_mul_cancel hu
  have h2 := Field.inv_mul_cancel hv
  simp only [Field.div_eq_mul_inv]
  calc
    a*u⁻¹ = (v*a)*(u⁻¹*v⁻¹) := by grind only
    _ = (u*b)*(u⁻¹*v⁻¹) := by rw [he]
    _ = b*v⁻¹ := by grind only

theorem RatPoly.eqAt_sound {K : Type u} [Field K] (v : K) {f : List Int} {a b : RatPoly}
    (hv : ev v f=0) (hl : (Int.cast (f.getLastD 0):K)≠0)
    (ha : (Int.cast a.den:K)≠0) (hb : (Int.cast b.den:K)≠0)
    (h : a.eqAt f b=true) : a.value v=b.value v := by
  have hz := check_sound v hv hl h
  rw [ev_add,ev_scale,ev_scale,Ring.intCast_neg] at hz
  have he : (Int.cast b.den:K)*ev v a.num=(Int.cast a.den:K)*ev v b.num := by grind only
  exact frac_of_cross ha hb he

theorem RatPoly.add_value {K : Type u} [Field K] (v : K) (a b : RatPoly)
    (ha : (Int.cast a.den:K)≠0) (hb : (Int.cast b.den:K)≠0) :
    (a.add b).value v=a.value v+b.value v := by
  have he := addReading_ev v 0 ⟨(a.num,[]),a.den⟩ ⟨(b.num,[]),b.den⟩ ha hb
  simpa [addReading,Reading.value,RatPoly.add,RatPoly.value,pairEv,pairAdd,
    scalePair,ev,smul,ERK12Native.add,Semiring.zero_mul,Semiring.add_zero] using he

private theorem invMul_eq {K : Type u} [Field K] {a b : K}
    (ha:a≠0) (hb:b≠0) : (a*b)⁻¹=a⁻¹*b⁻¹ := by
  have ea := Field.inv_mul_cancel ha
  have eb := Field.inv_mul_cancel hb
  have h : a*b≠0 := by
    intro hz
    have g := congrArg (fun z : K=>a⁻¹*b⁻¹*z) hz
    grind only
  have q := Field.inv_mul_cancel h
  grind only

theorem RatPoly.mul_value {K : Type u} [Field K] (v : K) (a b : RatPoly)
    (ha : (Int.cast a.den:K)≠0) (hb : (Int.cast b.den:K)≠0) :
    (a.mul b).value v=a.value v*b.value v := by
  simp only [RatPoly.mul,RatPoly.value,ev_mul,Field.div_eq_mul_inv,Ring.intCast_mul,invMul_eq ha hb]
  grind only

theorem RatPoly.scale_value {K : Type u} [Field K] (v : K) (z : Int) (a : RatPoly) :
    (a.scale z).value v=(Int.cast z:K)*a.value v := by
  simp only [RatPoly.scale,RatPoly.value,ev_scale,Field.div_eq_mul_inv]
  grind only
end ERK12Native
#print axioms ERK12Native.RatPoly.eqAt_sound
