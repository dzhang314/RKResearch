module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1StripInterchange
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read a signed linear combination of short diagonal tapes,
without forming a dense product. Tiny factors may be distributed
over shifted long atoms before slicing. No numeric input occurs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

private theorem atom_eval_split (x : ℤ) (d : ℕ) (p : ZP) :
    eval p x=eval (p.take d) x+x^d*eval (p.drop d) x := by
  have e:=tensor_component_read_split x Zsqrtd.re (0:Base) (0:Base) (1:Base) d [[p]]
  change (1:ℤ)*eval p x+0+0=
    ((1:ℤ)*eval (p.take d) x+0+0)+x^d*((1:ℤ)*eval (p.drop d) x+0+0) at e
  simpa only [one_mul,add_zero] using e

def integerStripValues (x : ℤ) (d : ℕ) : ℕ→ZP→ZP
  | 0,_=>[]
  | n+1,p=>eval (p.take d) x::integerStripValues x d n (p.drop d)

theorem integer_strip_values_eval (x : ℤ) (d n : ℕ) (p : ZP)
    (h : p.drop (d*n)=[]) :
    eval (integerStripValues x d n p) (x^d)=eval p x := by
  induction n generalizing p with
  | zero=>
    have z : p=[] := by simpa only [Nat.mul_zero,List.drop_zero] using h
    subst p
    rfl
  | succ n ih=>
    have ht : (p.drop d).drop (d*n)=[] := by
      simpa only [List.drop_drop,Nat.mul_succ,Nat.add_comm] using h
    simpa only [integerStripValues,eval,Int.cast_id,ih (p.drop d) ht]
      using (atom_eval_split x d p).symm

def weightedRead (x : ℤ) : List (ℤ×ZP)→ℤ
  | []=>0
  | a::as=>a.1*eval a.2 x+weightedRead x as

theorem weighted_read_append (x : ℤ) (a b : List (ℤ×ZP)) :
    weightedRead x (a++b)=weightedRead x a+weightedRead x b := by
  induction a with
  | nil=>simp only [List.nil_append,weightedRead,zero_add]
  | cons c a ih=>simp only [List.cons_append,weightedRead,ih,add_assoc]

/-- Terms of a small polynomial shifted by the fixed offset,
each subsequently multiplied by the same large atom. -/
def shiftedTerms (w : ℤ) (p : ZP) : ℕ→ZP→List (ℤ×ZP)
  | _,[]=>[]
  | j,c::cs=>(w*c,shift p j)::shiftedTerms w p (j+1) cs

theorem weighted_read_shifted_terms (x w : ℤ) (p : ZP) (j : ℕ) (c : ZP) :
    weightedRead x (shiftedTerms w p j c)=w*x^j*eval c x*eval p x := by
  induction c generalizing j with
  | nil=>simp only [shiftedTerms,weightedRead,eval,mul_zero,zero_mul]
  | cons r c ih=>
    simp only [shiftedTerms,weightedRead,eval_shift,ih,eval,Int.cast_id,pow_succ]
    ring

def weightedStripValues (x : ℤ) (d n : ℕ) (a : List (ℤ×ZP)) : ZP :=
  centerOneStripSum (a.map (fun t=>scale t.1 (integerStripValues x d n t.2)))

theorem weighted_strip_values_eval (x : ℤ) (d n : ℕ) (a : List (ℤ×ZP))
    (h : ∀ t∈a,t.2.length≤d*n) :
    eval (weightedStripValues x d n a) (x^d)=weightedRead x a := by
  induction a with
  | nil=>rfl
  | cons t a ih=>
    have ht : t.2.drop (d*n)=[] := List.drop_eq_nil_of_le (h t (by simp))
    have ha : ∀ u∈a,u.2.length≤d*n := fun u hu=>h u (List.mem_cons_of_mem t hu)
    calc
      _=t.1*eval t.2 x+eval (weightedStripValues x d n a) (x^d) := by
        simp only [weightedStripValues,List.map_cons,centerOneStripSum,eval_add,
          eval_scale,Int.cast_id,integer_strip_values_eval x d n t.2 ht]
      _=_ := by simp only [weightedRead,ih ha]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
