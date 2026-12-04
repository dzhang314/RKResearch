module

public import RKCert.ReviewedNative.IntegerPackedExprEquality
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.Chunked
open Packing
variable {R : Type*} [CommRing R]

theorem eval_append (p q : ZP) (x : R) :
    eval (p++q) x=eval p x+x^p.length*eval q x := by
  induction p with
  | nil=>simp [eval]
  | cons c p ih=>
    simp only [List.cons_append,eval,ih,List.length_cons,pow_succ]
    ring

theorem eval_singleton_one (x : R) : eval [1] x=1:=by simp [eval]

def readBlocks (x : R) : List ZP→R
  | []=>0
  | p::q=>eval p x+x^p.length*readBlocks x q

def weight : List ZP→ℕ
  | []=>0
  | p::q=>Packing.norm p+weight q

theorem values (x : R) (p : List ZP) : eval p.flatten x=readBlocks x p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>simp only [List.flatten_cons,eval_append,readBlocks,ih]

theorem weights (p : List ZP) : Packing.norm p.flatten=weight p := by
  induction p with
  | nil=>rfl
  | cons a p ih=>
    simpa only [List.flatten_cons,weight,Packing.norm,List.map_append,List.sum_append] using
      (congrArg (fun z=>Packing.norm a+z) ih)

def check (B : ℕ) (k : ℤ) (a s b n q : List ZP) :=
  decide (readBlocks (B:ℤ) a*readBlocks (B:ℤ) s+readBlocks (B:ℤ) b*readBlocks (B:ℤ) n=
    k*readBlocks (B:ℤ) q+1) &&
  decide (weight a*weight s+weight b*weight n+(k.natAbs*weight q+1)<B)

/-- A fixed integer congruence with Bézout multipliers can be checked using
short Horner blocks. The blocks change neither the polynomial nor its L1 bound. -/
theorem correct {B : ℕ} {k : ℤ} {a s b n q : List ZP} (x : R)
    (ok : check B k a s b n q=true) :
    eval a.flatten x*eval s.flatten x+eval b.flatten x*eval n.flatten x=(k:R)*eval q.flatten x+1 := by
  let l : Expr:=.plus (.times (.atom a.flatten) (.atom s.flatten)) (.times (.atom b.flatten) (.atom n.flatten))
  let r : Expr:=.plus (.coeff k (.atom q.flatten)) (.atom [1])
  have h:=Bool.and_eq_true_iff.mp ok
  have hn : Packing.norm [1]=1:=by decide
  have hx : equalCheck B l r=true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      simpa only [l,r,Packing.read,values,eval_singleton_one,Int.cast_id] using of_decide_eq_true h.1
    · apply decide_eq_true
      simpa only [l,r,bound,weights,hn] using of_decide_eq_true h.2
  simpa only [l,r,Packing.read,eval_singleton_one] using eq_of_packed x hx

end RKResearch.Certified.IntegerPolyRootReplay.Chunked
