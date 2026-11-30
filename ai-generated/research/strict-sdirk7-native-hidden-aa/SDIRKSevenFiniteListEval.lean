module
public import SDIRKSevenAACoeffEval
public import SDIRKSevenCoefficientResultant
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.CoefficientResultant
open scoped BigOperators

variable {A K : Type*} [CommRing K]

theorem coeffEval_fin_getD (f : A→K) (d : A) (d0 : f d=0) (x : K)
    (l : List A) (n : Nat) (cap : l.length≤n) :
    coeffEval f x l=∑ i : Fin n, f (l[i.val]?.getD d)*x^i.val := by
  induction n generalizing l with
  | zero =>
    have e : l=[] := List.length_eq_zero_iff.mp (by omega)
    simp [e,coeffEval]
  | succ n ih =>
    cases l with
    | nil => simp [coeffEval,d0]
    | cons a r =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,pow_zero,mul_one,
        Fin.val_succ,List.getElem?_cons_succ,pow_succ]
      have hr : r.length≤n := by simpa using cap
      change f a+x*coeffEval f x r=f a+∑ i : Fin n,
        f (r[i.val]?.getD d)*(x^i.val*x)
      rw [ih r hr,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _=>by ring)

theorem coeffEval_append_shift (f : A→K) (x : K) (p q : List A) :
    coeffEval f x (p++q)=coeffEval f x p+x^p.length*coeffEval f x q := by
  induction p with
  | nil => simp [coeffEval]
  | cons a p ih =>
    change f a+x*coeffEval f x (p++q)=(f a+x*coeffEval f x p)+x^(p.length+1)*coeffEval f x q
    rw [ih,pow_succ]
    ring

theorem coeffEval_map_list {B : Type*} (f : B→K) (g : A→B) (x : K) (p : List A) :
    coeffEval f x (p.map g)=coeffEval (f∘g) x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change f (g a)+x*coeffEval f x (p.map g)=f (g a)+x*coeffEval (f∘g) x p
    rw [ih]

theorem coeffEval_eq_of_support (p : List ℤ) (z : K) (shift normal : Nat)
    (p₀ : (p.take shift).all (·==0)=true) (ptail : (p.drop (shift+normal)).all (·==0)=true)
    (sz : shift≤p.length) :
    coeffEval (fun n : Int=>(n:K)) z p=
      z^shift*coeffEval (fun n : Int=>(n:K)) z ((p.drop shift).take normal) := by
  let f := fun n : Int=>(n:K)
  have z₀ : ∀ n : Int, (n==0)=true→f n=0 := by intro n h; rw [beq_iff_eq.mp h]; exact Int.cast_zero
  have head := coeffEval_of_zero f z _ _ p₀ z₀
  have tail := coeffEval_of_zero f z _ _ ptail z₀
  have main := coeffEval_append_shift f z (p.take shift) (p.drop shift)
  rw [List.take_append_drop,head,zero_add,List.length_take,Nat.min_eq_left sz] at main
  have next := coeffEval_append_shift f z ((p.drop shift).take normal) ((p.drop shift).drop normal)
  rw [List.take_append_drop,List.drop_drop,tail,mul_zero,add_zero] at next
  rw [main,next]

#print axioms coeffEval_fin_getD
#print axioms coeffEval_eq_of_support
end RKResearch.Certified.MixedResidue.AAFour
end
