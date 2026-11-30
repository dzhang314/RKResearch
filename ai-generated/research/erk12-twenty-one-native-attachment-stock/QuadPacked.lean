module

public import PackedRoot
public import ScalarCore

/-! Sound packed cell operations in the quadratic root tower, with
explicit shared-denominator witnesses to keep the actual checks small. -/

@[expose] public section
namespace ERK12Native.QuadPacked
open Lean.Grind PackedRoot
attribute [local instance] Lean.Grind.Ring.intCast
noncomputable section

structure Fmt where
  even : PackedRoot.Expr
  odd : PackedRoot.Expr
  den : Int

def Fmt.of (a : Reading) : Fmt := ⟨.atom a.num.1,.atom a.num.2,a.den⟩

def Fmt.value {K : Type u} [Field K] (v s : K) (a : Fmt) : K :=
  (PackedRoot.read v a.even+s*PackedRoot.read v a.odd) / (Int.cast a.den:K)

theorem Fmt.of_value {K : Type u} [Field K] (v s : K) (a : Reading) :
    (Fmt.of a).value v s = a.value v s := rfl

def Fmt.scale (a : Fmt) (n d : Int) : Fmt := ⟨.scale n a.even,.scale n a.odd,d*a.den⟩

private theorem prod_ne {K : Type u} [Field K] {x y : K}
    (hx : x≠0) (hy : y≠0) : x*y≠0 := by
  intro h
  have hz := congrArg (fun z : K=>x⁻¹*z) h
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel hx,Semiring.one_mul,Semiring.mul_zero] at hz
  exact hy hz

private theorem product_inv {K : Type u} [Field K] {x y : K}
    (hx : x≠0) (hy : y≠0) : (x*y)⁻¹=x⁻¹*y⁻¹ := by
  have h := Field.inv_mul_cancel (prod_ne hx hy)
  have he := Field.inv_mul_cancel hx
  have ho := Field.inv_mul_cancel hy
  grind only

theorem Fmt.scale_value {K : Type u} [Field K] (v s : K) (a : Fmt) (n d : Int)
    (hd : (Int.cast d:K)≠0) (ha : (Int.cast a.den:K)≠0) :
    (a.scale n d).value v s=((Int.cast n:K)/(Int.cast d:K))*a.value v s := by
  simp only [Fmt.scale,Fmt.value,PackedRoot.read,Field.div_eq_mul_inv,Ring.intCast_mul,product_inv hd ha]
  grind only

def Fmt.mul (sd : Int) (sq : List Int) (a b : Fmt) : Fmt :=
  ⟨.plus (.scale sd (.times a.even b.even)) (.times (.atom sq) (.times a.odd b.odd)),
   .scale sd (.plus (.times a.even b.odd) (.times a.odd b.even)),
   sd*a.den*b.den⟩

theorem Fmt.mul_value {K : Type u} [Field K] (v s : K) (sd : Int) (sq : List Int)
    (a b : Fmt) (hs : ev v sq=(Int.cast sd:K)*s*s)
    (hd : (Int.cast sd:K)≠0) (ha : (Int.cast a.den:K)≠0) (hb : (Int.cast b.den:K)≠0) :
    (Fmt.mul sd sq a b).value v s=a.value v s*b.value v s := by
  have hsdi := Field.inv_mul_cancel hd
  simp only [Fmt.mul,Fmt.value,PackedRoot.read,hs,Field.div_eq_mul_inv,Ring.intCast_mul,
    product_inv hd ha, product_inv (prod_ne hd ha) hb]
  grind only

structure Share where
  f : Fmt
  multiple : Int

def share (d : Int) (a : List Share) : Fmt :=
  ⟨a.foldr (fun t e=>.plus (.scale t.multiple t.f.even) e) (.atom []),
   a.foldr (fun t e=>.plus (.scale t.multiple t.f.odd) e) (.atom []),
   d⟩

def shareOK (d : Int) (a : List Share) : Bool :=
  (d != 0) && a.all (fun t=>(t.f.den*t.multiple==d) && (t.f.den != 0))

theorem share_value {K : Type u} [Field K] (v s : K) (d : Int) (a : List Share)
    (hd : (Int.cast d:K)≠0)
    (hguard : ∀ t∈a, (Int.cast t.f.den:K)≠0 ∧ t.f.den*t.multiple=d) :
    (share d a).value v s=(a.map (fun t=>t.f.value v s)).sum := by
  induction a with
  | nil => simp [share,Fmt.value,PackedRoot.read,ev,Semiring.mul_zero,Semiring.zero_mul,
      Semiring.add_zero,Field.div_eq_mul_inv]
  | cons t l ih =>
    have h := hguard t (List.mem_cons_self ..)
    have ht : (Int.cast t.f.den:K)*(Int.cast t.multiple:K)=(Int.cast d:K) := by
      rw [←Ring.intCast_mul,h.2]
    have hh := ih (fun u hu=>hguard u (List.mem_cons_of_mem t hu))
    simp only [List.map_cons,List.sum_cons,←hh]
    change
      ((Int.cast t.multiple:K)*PackedRoot.read v t.f.even+
          PackedRoot.read v (share d l).even+
        s*((Int.cast t.multiple:K)*PackedRoot.read v t.f.odd+PackedRoot.read v (share d l).odd))
          /(Int.cast d:K)=_
    have q := frac_of_cross hd h.1 (a := (Int.cast t.multiple:K)*
      (PackedRoot.read v t.f.even+s*PackedRoot.read v t.f.odd)) (b:=PackedRoot.read v t.f.even+s*PackedRoot.read v t.f.odd)
       (by grind only)
    simp only [Fmt.value] at ⊢
    simp only [share] at ⊢
    rw [←q]
    simp only [Field.div_eq_mul_inv]
    grind only

structure CellCert where
  even : PackedRoot.Cert
  odd : PackedRoot.Cert

def cross (a b : Fmt) (odd : Bool) : PackedRoot.Expr :=
  .minus (.scale b.den (if odd then a.odd else a.even))
    (.scale a.den (if odd then b.odd else b.even))

def CellCert.check (base : List Int) (a b : Fmt) (cc : CellCert) : Bool :=
  cc.even.check base (cross a b false) && cc.odd.check base (cross a b true)

theorem CellCert.sound {K : Type u} [Field K] (v s : K) (base : List Int) (a b : Fmt)
    (cc : CellCert) (hf : ev v base=0) (ha : (Int.cast a.den:K)≠0) (hb : (Int.cast b.den:K)≠0)
    (he : (Int.cast cc.even.mult:K)≠0) (ho : (Int.cast cc.odd.mult:K)≠0)
    (hc : cc.check base a b=true) :
    a.value v s=b.value v s := by
  simp only [CellCert.check,Bool.and_eq_true] at hc
  have u := cc.even.sound v base (cross a b false) hf he hc.1
  have w := cc.odd.sound v base (cross a b true) hf ho hc.2
  simp only [cross,PackedRoot.read,Bool.false_eq_true,ite_false,ite_true] at u w
  apply frac_of_cross ha hb
  grind only

end
end ERK12Native.QuadPacked

#print axioms ERK12Native.QuadPacked.share_value
#print axioms ERK12Native.QuadPacked.CellCert.sound
