module

public import RKCert.ReviewedNative.IntegerPolyRootReplay
public import Mathlib.Algebra.Ring.Int.Defs

import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Exact integer-grid observations for a quotient identity. Closed checks
evaluate Horner lists and never construct the dense residual list. The
proof cancels distinct integer differences only over Int. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.GridObservation

/-- The Horner evaluations of the proper nonempty suffixes, in their
original order. This proof-side synthetic quotient is not computed by
the executable observation checker. -/
private def quotientAt (a : Int) : ZP → ZP
  | [] => []
  | [_] => []
  | _ :: b :: p => eval (b :: p) a :: quotientAt a (b :: p)

private theorem quotientAt_length (a : Int) (p : ZP) :
    (quotientAt a p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      simp only [quotientAt, List.length_cons, ih, Nat.add_one_sub_one]

private theorem read_at_split {K : Type*} [CommRing K] (a : Int) (p : ZP) (x : K) :
    eval p x = ((eval p a : Int) : K) + (x-(a : K))*eval (quotientAt a p) x := by
  induction p with
  | nil => simp [eval, quotientAt]
  | cons c p ih =>
    cases p with
    | nil => simp [eval, quotientAt]
    | cons b p =>
      change (c : K)+x*eval (b::p) x =
        ((c+a*eval (b::p) a : Int) : K) +
          (x-(a : K))*(((eval (b::p) a : Int) : K) + x*eval (quotientAt a (b::p)) x)
      rw [Int.cast_add, Int.cast_mul, ih]
      ring

/-- The interpolation argument takes place over Int, even if the final
coefficient ring has zero divisors or identifies some of the nodes. -/
theorem eval_zero_of_int_grid {K : Type*} [CommRing K] (nodes : List Int) (p : ZP)
    (distinct : nodes.Nodup) (length_ok : p.length ≤ nodes.length)
    (zero_at : ∀ a ∈ nodes, eval p a = 0) (y : K) : eval p y = 0 := by
  induction nodes generalizing p with
  | nil =>
    cases p with
    | nil => rfl
    | cons c p => simp at length_ok
  | cons a tail ih =>
    obtain ⟨not_mem, nd⟩ := List.nodup_cons.mp distinct
    have ha := zero_at a List.mem_cons_self
    have hq_len : (quotientAt a p).length ≤ tail.length := by
      rw [quotientAt_length]
      simp only [List.length_cons] at length_ok
      omega
    have hq_zero : ∀ b ∈ tail, eval (quotientAt a p) b = 0 := by
      intro b mem
      have hb := zero_at b (List.mem_cons_of_mem _ mem)
      have hba : b ≠ a := by
        intro e
        exact not_mem (e ▸ mem)
      have he := read_at_split a p b
      rw [hb, ha] at he
      have hp : (b-a)*eval (quotientAt a p) b = 0 := by
        simpa only [Int.cast_id, zero_add] using he.symm
      exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hba)
    have hq := ih (quotientAt a p) nd hq_len hq_zero
    rw [read_at_split a p y,ha,hq,Int.cast_zero,mul_zero,add_zero]

private theorem length_add (p q : ZP) : (add p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q =>
      simp only [add,List.length_cons,ih]
      omega

private theorem length_mul_le (p q : ZP) :
    (mul p q).length ≤ p.length + max q.length 1 - 1 := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    rw [mul,length_add]
    simp only [scale,List.length_map,List.length_cons]
    have hq : q.length ≤ max q.length 1 := Nat.le_max_left _ _
    have h1 : 1 ≤ max q.length 1 := Nat.le_max_right _ _
    apply max_le <;> omega

private theorem length_sub (p q : ZP) :
    (sub p q).length = max p.length q.length := by
  rw [sub,length_add]
  simp [scale]

/-- Length budget for the coefficient list p*q-r-P*quotient, without
multiplying coefficient lists. The maxima handle empty padded arguments. -/
def budget (p q P quotient r : ZP) : Nat :=
  max (max (p.length + max q.length 1 - 1) r.length)
    (P.length + max quotient.length 1 - 1)

def check (p q P quotient r : ZP) (nodes : List Int) : Bool :=
  nodes.all (fun z => decide
    (eval p z * eval q z - eval r z = eval P z * eval quotient z))

theorem check_append (p q P quotient r : ZP) (xs ys : List Int) :
    check p q P quotient r (xs ++ ys) =
      (check p q P quotient r xs && check p q P quotient r ys) := by
  unfold check
  rw [List.all_append]

/-- Agreement at enough distinct integer points proves the quotient identity
after any evaluation, without a field or monicity assumption. -/
theorem eval_identity {K : Type*} [CommRing K] (x : K)
    {p q P quotient r : ZP} {nodes : List Int}
    (distinct : nodes.Nodup) (size_ok : budget p q P quotient r ≤ nodes.length)
    (paid : check p q P quotient r nodes = true) :
    eval p x * eval q x - eval r x = eval P x * eval quotient x := by
  let residual := sub (sub (mul p q) r) (mul P quotient)
  have hlen : residual.length ≤ nodes.length := by
    dsimp only [residual]
    rw [length_sub,length_sub]
    exact (max_le_max (max_le_max (length_mul_le p q) le_rfl)
      (length_mul_le P quotient)).trans size_ok
  unfold check at paid
  have hzero : ∀ z ∈ nodes, eval residual z = 0 := by
    intro z hz
    have hz' : eval p z * eval q z - eval r z = eval P z * eval quotient z :=
      of_decide_eq_true (List.all_eq_true.mp paid z hz)
    simp only [residual,eval_sub,eval_mul,hz',sub_self]
  have h := eval_zero_of_int_grid nodes residual distinct hlen hzero x
  apply sub_eq_zero.mp
  simpa only [residual,eval_sub,eval_mul] using h

theorem eval_product_at_root {K : Type*} [CommRing K] {x : K}
    {p q P quotient r : ZP} {nodes : List Int} (root : eval P x = 0)
    (distinct : nodes.Nodup) (size_ok : budget p q P quotient r ≤ nodes.length)
    (paid : check p q P quotient r nodes = true) :
    eval p x * eval q x = eval r x := by
  have h := eval_identity x distinct size_ok paid
  rw [root,zero_mul] at h
  exact sub_eq_zero.mp h

end RKResearch.Certified.IntegerPolyRootReplay.GridObservation
