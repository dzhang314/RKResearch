module

public import RKCert.ReviewedNative.PackedResidueScaleReadout

@[expose] public section

namespace RKResearch.Certified.IntegerPolyRootReplay.ScaledResidueChain

open PackedResidueProduct

structure Value where
  content : Int
  residue : ZP

def Value.read {K : Type*} [CommRing K] (s : Value) (x : K) : K :=
  eval (scale s.content s.residue) x

/-- The intended circuit is separate from the untrusted value and witness data. -/
inductive Op
  | lin (left right : Nat) (u v : Int)
  | mul (left right : Nat)

def Op.parents : Op → Nat × Nat
  | .lin i j _ _ => (i,j)
  | .mul i j => (i,j)

def Op.applyValues {K : Type*} [CommRing K] (o : Op) (a b : K) : K :=
  match o with
  | .lin _ _ u v => (u : K)*a+(v : K)*b
  | .mul _ _ => a*b

inductive Witness
  | lin (common a b localScale : Int)
  | mul (width : Nat) (localScale : Int) (quotient : ZP)

structure Row where
  out : Value
  witness : Witness

/-- Only local identities are checked. No gcd, inverses or normalization
are needed for soundness, even if one of the scales is zero. -/
def rowOK (P : ZP) (o : Op) (w : Witness) (p q r : Value) : Prop :=
  match o, w with
  | .lin _ _ u v, .lin g a b k =>
    u*p.content = g*a ∧ v*q.content = g*b ∧ r.content = g*k ∧
      add (scale a p.residue) (scale b q.residue) = scale k r.residue
  | .mul _ _, .mul n k quotient =>
    r.content = p.content*q.content*k ∧
      packedEq n P p.residue q.residue quotient (scale k r.residue) ∧
      coefficientCost P p.residue q.residue quotient (scale k r.residue) < 2^n
  | _, _ => False

theorem row_read {K : Type*} [CommRing K] {x : K} {P : ZP}
    (root : eval P x = 0) {o : Op} {w : Witness} {p q r : Value}
    (ok : rowOK P o w p q r) :
    r.read x = o.applyValues (p.read x) (q.read x) := by
  cases o with
  | lin i j u v =>
    cases w with
    | mul n k quotient => exact False.elim ok
    | lin g a b k =>
      simp only [rowOK] at ok
      rcases ok with ⟨ha, hb, hc, hr⟩
      have A : (u : K)*(p.content : K) = (g : K)*(a : K) := by
        simpa only [Int.cast_mul] using congrArg (fun t : Int => (t : K)) ha
      have B : (v : K)*(q.content : K) = (g : K)*(b : K) := by
        simpa only [Int.cast_mul] using congrArg (fun t : Int => (t : K)) hb
      have C : (a : K)*eval p.residue x + (b : K)*eval q.residue x =
          (k : K)*eval r.residue x := by
        simpa only [eval_add, eval_scale] using congrArg (fun t => eval t x) hr
      simp only [Value.read, Op.applyValues, eval_scale, hc, Int.cast_mul]
      calc
        _ = (g : K)*((k : K)*eval r.residue x) := by simp only [mul_assoc]
        _ = (g : K)*((a : K)*eval p.residue x + (b : K)*eval q.residue x) := by rw [C]
        _ = _ := by simp only [mul_add, ← mul_assoc, ← A, ← B]
  | mul i j =>
    cases w with
    | lin g a b k => exact False.elim ok
    | mul n k quotient =>
      simp only [rowOK] at ok
      rcases ok with ⟨hc, hp, hn⟩
      simpa only [Value.read, Op.applyValues, hc] using
        eval_scaled_product (w := n) (P := P) (p := p.residue)
          (q := q.residue) (quotient := quotient) (r := r.residue)
          root p.content q.content k hp hn

def stepOK (P : ZP) (env : List Value) (o : Op) (r : Row) : Prop :=
  match env[o.parents.1]?, env[o.parents.2]? with
  | some a, some b => rowOK P o r.witness a b r.out
  | _, _ => False

def stepValue {K : Type*} [CommRing K] (env : List K) (o : Op) : Option K :=
  match env[o.parents.1]?, env[o.parents.2]? with
  | some a, some b => some (o.applyValues a b)
  | _, _ => none

theorem step_read {K : Type*} [CommRing K] {x : K} {P : ZP}
    (root : eval P x = 0) {env : List Value} {o : Op} {r : Row}
    (ok : stepOK P env o r) :
    stepValue (env.map (fun s => s.read x)) o = some (r.out.read x) := by
  cases ha : env[o.parents.1]? with
  | none => simp [stepOK, ha] at ok
  | some a =>
    cases hb : env[o.parents.2]? with
    | none => simp [stepOK, ha, hb] at ok
    | some b =>
      have h : rowOK P o r.witness a b r.out := by
        simpa only [stepOK, ha, hb] using ok
      simpa only [stepValue, List.getElem?_map, ha, hb, Option.map_some] using
        congrArg some (row_read root h).symm

/-- Both lists must end together; invalid, including forward, references fail. -/
def traceOK (P : ZP) (env : List Value) : List Op → List Row → Prop
  | [], [] => True
  | o::ops, r::rows => stepOK P env o r ∧ traceOK P (env ++ [r.out]) ops rows
  | _, _ => False

def run {K : Type*} [CommRing K] (env : List K) : List Op → Option (List K)
  | [] => some env
  | o::ops =>
    match stepValue env o with
    | none => none
    | some a => run (env ++ [a]) ops

theorem trace_read {K : Type*} [CommRing K] {x : K} {P : ZP}
    (root : eval P x = 0) (ops : List Op) (rows : List Row) (env : List Value)
    (ok : traceOK P env ops rows) :
    run (env.map (fun s => s.read x)) ops =
      some ((env ++ rows.map Row.out).map (fun s => s.read x)) := by
  induction ops generalizing rows env with
  | nil =>
    cases rows with
    | nil => simp only [run, List.map_nil, List.append_nil]
    | cons r rows => exact False.elim ok
  | cons o ops ih =>
    cases rows with
    | nil => exact False.elim ok
    | cons r rows =>
      change stepOK P env o r ∧ traceOK P (env ++ [r.out]) ops rows at ok
      rcases ok with ⟨ho, ht⟩
      rw [run, step_read root ho]
      simpa only [List.map_cons, List.map_nil, List.map_append, List.append_assoc, List.singleton_append] using
        ih rows (env ++ [r.out]) ht

/-- A computational checker for a fixed operation list. Clients can use it locally without installing a global instance. -/
def rowDecide (P : ZP) (o : Op) (w : Witness) (p q r : Value) :
    Decidable (rowOK P o w p q r) := by
  cases o with
  | lin i j u v =>
    cases w with
    | lin g a b k =>
      simp only [rowOK]
      infer_instance
    | mul n k quotient => exact isFalse id
  | mul i j =>
    cases w with
    | lin g a b k => exact isFalse id
    | mul n k quotient =>
      simp only [rowOK, packedEq]
      infer_instance

def stepDecide (P : ZP) (env : List Value) (o : Op) (r : Row) :
    Decidable (stepOK P env o r) := by
  cases ha : env[o.parents.1]? with
  | none => simpa only [stepOK, ha] using (isFalse id : Decidable False)
  | some a =>
    cases hb : env[o.parents.2]? with
    | none => simpa only [stepOK, ha, hb] using (isFalse id : Decidable False)
    | some b =>
      simpa only [stepOK, ha, hb] using rowDecide P o r.witness a b r.out

def traceDecide (P : ZP) (env : List Value) :
    (ops : List Op) → (rows : List Row) → Decidable (traceOK P env ops rows)
  | [], [] => isTrue True.intro
  | [], _::_ => isFalse id
  | _::_, [] => isFalse id
  | o::ops, r::rows =>
    letI : Decidable (stepOK P env o r) := stepDecide P env o r
    letI : Decidable (traceOK P (env ++ [r.out]) ops rows) :=
      traceDecide P (env ++ [r.out]) ops rows
    inferInstanceAs (Decidable (stepOK P env o r ∧ traceOK P (env ++ [r.out]) ops rows))

end RKResearch.Certified.IntegerPolyRootReplay.ScaledResidueChain
