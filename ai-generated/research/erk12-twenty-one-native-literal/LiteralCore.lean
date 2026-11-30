module

public import Congruence

@[expose] public section
namespace ERK12Native
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

def zpair : Pair := ([],[])
def scalePair (a : Int) (p : Pair) : Pair := (smul a p.1,smul a p.2)
def sumPair : List Pair → Pair
  | [] => zpair
  | p::ps => pairAdd p (sumPair ps)
def eqPoly (p q : List Int) : Bool := (add p (smul (-1) q)).all (·==0)
def eqPair (p q : Pair) : Bool := eqPoly p.1 q.1 && eqPoly p.2 q.2

theorem pairEv_zero {K : Type u} [CommRing K] (x s : K) : pairEv x s zpair=0 := by
  simp [zpair,pairEv,ev,Semiring.mul_zero,Semiring.add_zero]
theorem pairEv_scale {K : Type u} [CommRing K] (x s : K) (m : Int) (p : Pair) :
    pairEv x s (scalePair m p)=(Int.cast m : K)*pairEv x s p := by
  simp only [pairEv,scalePair,ev_scale]
  grind only
theorem ev_eqPoly {K : Type u} [CommRing K] (x : K) {p q : List Int} (h : eqPoly p q=true) :
    ev x p=ev x q := by
  have hn := allZero_ev x _ h
  rw [ev_add,ev_scale] at hn
  rw [show (Int.cast (-1 : Int):K) = -(1:K) by rw [Ring.intCast_neg,Ring.intCast_one]] at hn
  grind only
theorem ev_eqPair {K : Type u} [CommRing K] (x s : K) {p q : Pair} (h : eqPair p q=true) :
    pairEv x s p=pairEv x s q := by
  simp only [eqPair,Bool.and_eq_true] at h
  unfold pairEv
  rw [ev_eqPoly x h.1,ev_eqPoly x h.2]
theorem pairEv_sum {K : Type u} [CommRing K] (x s : K) (ps : List Pair) :
    pairEv x s (sumPair ps)=(ps.map (pairEv x s)).sum := by
  induction ps with
  | nil => exact pairEv_zero x s
  | cons p ps ih => simp only [sumPair,pairEv_add,ih,List.map_cons,List.sum_cons]

structure Reading where
  num : Pair
  den : Int
  deriving Inhabited
def Reading.value {K : Type u} [Field K] (x s : K) (r : Reading) : K :=
  pairEv x s r.num / (Int.cast r.den : K)
def Reading.eqCheck (a b : Reading) : Bool :=
  eqPair (scalePair b.den a.num) (scalePair a.den b.num)
theorem Reading.eqSound {K : Type u} [Field K] (x s : K) {a b : Reading}
    (ha : (Int.cast a.den : K) ≠ 0) (hb : (Int.cast b.den : K) ≠ 0)
    (h : a.eqCheck b=true) : a.value x s=b.value x s := by
  have e := ev_eqPair x s h
  simp only [pairEv_scale] at e
  have aa := Field.inv_mul_cancel ha
  have bb := Field.inv_mul_cancel hb
  simp only [Reading.value,Field.div_eq_mul_inv]
  calc
    pairEv x s a.num * (Int.cast a.den:K)⁻¹
      = ((Int.cast b.den:K)*pairEv x s a.num) *
           ((Int.cast a.den:K)⁻¹*(Int.cast b.den:K)⁻¹) := by grind only
    _ = ((Int.cast a.den:K)*pairEv x s b.num) *
           ((Int.cast a.den:K)⁻¹*(Int.cast b.den:K)⁻¹) := by rw [e]
    _ = pairEv x s b.num * (Int.cast b.den:K)⁻¹ := by grind only

structure RawRow where
  terms : List Pair
  den : Int
  deriving Inhabited
def RawRow.summed (r : RawRow) : Reading := ⟨sumPair r.terms,r.den⟩
def RawRow.entry {K : Type u} [Field K] (x s : K) (r : RawRow) (j : Nat) : K :=
  (⟨r.terms[j]?.getD zpair,r.den⟩ : Reading).value x s
theorem value_unused {K : Type u} [Field K] (x s : K) (r : RawRow) (j : Nat)
    (h : r.terms.length≤j) : r.entry x s j=0 := by
  simp [RawRow.entry, List.getElem?_eq_none h, Reading.value,pairEv_zero,
    Field.div_eq_mul_inv,Semiring.zero_mul]

/-- Padding a row by absent columns does not alter a summation. -/
theorem sum_getD {K : Type u} [CommRing K] {α : Type v}
    (f : α→K) (z : α) (hzero : f z=0) (n : Nat) (as : List α) (h : as.length≤n) :
    ((List.range n).map (fun i=>f (as[i]?.getD z))).sum=(as.map f).sum := by
  induction n generalizing as with
  | zero =>
    have hz : as=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst as
    rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
    cases as with
    | nil =>
      simp only [List.getElem?_nil,Option.getD_none,List.map_nil,List.sum_nil,Function.comp_def,hzero,
        AddCommMonoid.zero_add]
      simpa only [List.getElem?_nil,Option.getD_none,List.map_nil,List.sum_nil,hzero] using
        (ih ([]:List α) (by simp))
    | cons a as =>
      simp only [List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.sum_cons,
        Function.comp_def,List.getElem?_cons_succ]
      rw [ih as (by simpa using h)]

private theorem row_sum_mul {K : Type u} [CommRing K] (as : List K) (q : K) :
    (as.map (fun a=>a*q)).sum=as.sum*q := by
  induction as with
  | nil => simpa only [List.map_nil,List.sum_nil] using (Semiring.zero_mul q).symm
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Semiring.right_distrib]

/-- The literal list value is the sum of the actual bounded entries, with zero padding. -/
theorem row_sum_realized {K : Type u} [Field K] (x s : K) (n : Nat) (r : RawRow)
    (h : r.terms.length≤n) :
    ((List.range n).map (r.entry x s)).sum=r.summed.value x s := by
  unfold RawRow.entry
  let f : Pair→K := fun p=>(⟨p,r.den⟩ : Reading).value x s
  change ((List.range n).map (fun i=>f (r.terms[i]?.getD zpair))).sum=_
  rw [sum_getD f zpair (by simp [f,Reading.value,pairEv_zero,Field.div_eq_mul_inv,
    Semiring.zero_mul]) _ _ h]
  simp only [f,RawRow.summed,Reading.value,Field.div_eq_mul_inv,pairEv_sum]
  simpa only [List.map_map,Function.comp_def] using
    row_sum_mul (r.terms.map (pairEv x s)) (Int.cast r.den : K)⁻¹


theorem row_sum_map {K : Type u} [Field K] (x s : K) (r : RawRow) :
    r.summed.value x s=(r.terms.map (fun p=>(⟨p,r.den⟩ : Reading).value x s)).sum := by
  simp only [RawRow.summed,Reading.value,Field.div_eq_mul_inv,pairEv_sum]
  simpa only [List.map_map,Function.comp_def] using
    (row_sum_mul (r.terms.map (pairEv x s)) (Int.cast r.den : K)⁻¹).symm

theorem zip_getD {α β : Type} (p : List α) (q : List β) (hpq : p.length=q.length)
    (a : α) (b : β) (n : Nat) :
    ((p.zip q)[n]?.getD (a,b))=(p[n]?.getD a,q[n]?.getD b) := by
  induction p generalizing q n with
  | nil =>
    have hq : q=[] := List.length_eq_zero_iff.mp hpq.symm
    subst q
    simp
  | cons aj p ih =>
    cases q with
    | nil => simp at hpq
    | cons bj q =>
      have h : p.length=q.length := by simpa using hpq
      cases n with
      | zero => rfl
      | succ n =>
        simp only [List.zip_cons_cons,List.getElem?_cons_succ]
        exact ih q h n

theorem selected_map_sum {K : Type u} [CommRing K] {α : Type} {k : Nat}
    (p : List (Nat×α)) (v : α→K) :
    ((p.filterMap (fun (a,x)=>if a=k then some x else none)).map v).sum =
      (p.map (fun (a,x)=>if a=k then v x else 0)).sum := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | mk z b =>
      by_cases h : z=k
      · simp [h,ih]
      · simp [h,ih,AddCommMonoid.zero_add]


def addReading (p q : Reading) : Reading :=
  ⟨pairAdd (scalePair q.den p.num) (scalePair p.den q.num),p.den*q.den⟩
theorem addReading_ev {K : Type u} [Field K] (x s : K) (p q : Reading)
    (h1 : (Int.cast p.den:K)≠0) (h2 : (Int.cast q.den:K)≠0) :
    (addReading p q).value x s=p.value x s+q.value x s := by
  have a := Field.inv_mul_cancel h1
  have b := Field.inv_mul_cancel h2
  simp only [addReading,Reading.value,pairEv_add,pairEv_scale,Field.div_eq_mul_inv,Ring.intCast_mul]
  have h : ((Int.cast p.den : K)*(Int.cast q.den : K))⁻¹ *
      ((Int.cast p.den : K)*(Int.cast q.den : K)) = 1 := by
    apply Field.inv_mul_cancel
    intro hz
    have he := congrArg (fun z : K => (Int.cast p.den : K)⁻¹ * (Int.cast q.den : K)⁻¹ * z) hz
    grind only
  have e : ((Int.cast p.den : K)*(Int.cast q.den : K))⁻¹ =
      (Int.cast p.den : K)⁻¹*(Int.cast q.den : K)⁻¹ := by grind only
  rw [e]
  grind only

end ERK12Native
#print axioms ERK12Native.Reading.eqSound
#print axioms ERK12Native.value_unused
