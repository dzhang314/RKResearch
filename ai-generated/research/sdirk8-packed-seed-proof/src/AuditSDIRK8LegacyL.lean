module

public import Mathlib.Algebra.Ring.Basic
public import RKCert.ReviewedNative.SDIRK8ACWordWitnessConstructCore
public import AuditSDIRK8NodalMoments
import RKCert.ReviewedNative.ObservedIndexedFold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Init.Data.List.Range
import Init.Data.List.Nat.TakeDrop

public section

/-! Append in the actual legacy-read client. The helpers are representation
independent and observe the exact list shape used by both stored constructors. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

private def affineTail {A : Type*} (middle : A → A → A) (a : A) : List A → List A
  | [] => [a]
  | b :: bs => middle a b :: affineTail middle b bs

private theorem affineTail_zip {A : Type*} (middle : A → A → A)
    (fallback a : A) (as : List A) :
    affineTail middle a as =
      (((a :: as).zip as).map (fun (b,c) => middle b c)) ++ [(a :: as).getLastD fallback] := by
  induction as generalizing a with
  | nil =>
      simp only [affineTail, List.zip_nil_right, List.map_nil, List.nil_append,
        List.getLastD_cons, List.getLastD_nil]
  | cons b bs ih =>
      rw [affineTail, ih b]
      simp only [List.zip_cons_cons, List.map_cons, List.cons_append, List.getLastD_cons]

private theorem affineTail_length {A : Type*} (middle : A → A → A) (a : A) (p : List A) :
    (affineTail middle a p).length = p.length + 1 := by
  induction p generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [affineTail, List.length_cons, ih]

private theorem observe_affineTail {A K : Type*} (read : A → K)
    (middle : A → A → A) (mid : K → K → K)
    (pay : ∀ a b, read (middle a b) = mid (read a) (read b)) (a : A) (p : List A) :
    (affineTail middle a p).map read = affineTail mid (read a) (p.map read) := by
  induction p generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [affineTail, List.map_cons, pay, ih]

private def scalarStep {K : Type*} [Ring K] (x : K) : List K → List K
  | [] => []
  | a :: as => -(x * a) :: affineTail (fun b c => b - x * c) a as

private theorem observe_affineStep {A K : Type*} [Ring K] (read : A → K)
    (step : List A → List A) (fallback : A) (leading : A → A) (middle : A → A → A) (x : K)
    (empty : step [] = [])
    (shape : ∀ a as, step (a :: as) =
      [leading a] ++ (((a :: as).zip as).map (fun (b,c) => middle b c)) ++
        [(a :: as).getLastD fallback])
    (payLead : ∀ a, read (leading a) = -(x * read a))
    (payMid : ∀ a b, read (middle a b) = read a - x * read b) (p : List A) :
    (step p).map read = scalarStep x (p.map read) := by
  cases p with
  | nil => simp only [empty, List.map_nil, scalarStep]
  | cons a as =>
      rw [shape a as, List.append_assoc, ← affineTail_zip middle fallback a as,
        List.cons_append, List.nil_append]
      simp only [List.map_cons, payLead, observe_affineTail read middle (fun b c => b - x * c) payMid, scalarStep]

private theorem observe_fold {A B J : Type*} (read : A → B)
    (old : A → J → A) (new : B → J → B) (js : List J)
    (pay : ∀ a j, j ∈ js → read (old a j) = new (read a) j) (a : A) :
    read (js.foldl old a) = js.foldl new (read a) := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
      simp only [List.foldl_cons]
      have h := ih (pay := fun b k hk => pay b k (List.mem_cons_of_mem _ hk)) (a := old a j)
      rw [h, pay a j (by simp)]

private theorem scalarStep_length {K : Type*} [Ring K] (x : K) (p : List K) (hne : p ≠ []) :
    (scalarStep x p).length = p.length + 1 := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons a as => simp only [scalarStep, List.length_cons, affineTail_length]

private theorem scalarFold_length {K J : Type*} [Ring K] (x : J → K)
    (js : List J) (p : List K) (hne : p ≠ []) :
    (js.foldl (fun a j => scalarStep (x j) a) p).length = p.length + js.length := by
  induction js generalizing p with
  | nil => simp
  | cons j js ih =>
      have hs := scalarStep_length (x j) p hne
      have hn : scalarStep (x j) p ≠ [] := by
        intro h
        rw [h, List.length_nil] at hs
        omega
      rw [List.foldl_cons, ih _ hn, hs, List.length_cons]
      omega

/-- Scale each coefficient by one power of `d` per remaining degree slot. -/
private def regrade {K : Type*} [CommRing K] (d : K) : List K → List K
  | [] => []
  | a :: as => (d^as.length * a) :: regrade d as

private theorem regrade_length {K : Type*} [CommRing K] (d : K) (p : List K) :
    (regrade d p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih => simp only [regrade, List.length_cons, ih]

private theorem regrade_coeff {K : Type*} [CommRing K] (d : K)
    (p : List K) (k : ℕ) (hk : k < p.length) :
    (regrade d p).getD k 0 = d^(p.length - 1 - k) * p.getD k 0 := by
  induction p generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases k with
      | zero =>
          simp only [regrade, List.getD_cons_zero, List.length_cons, Nat.add_sub_cancel,
            Nat.sub_zero]
      | succ k =>
          have hlt : k < as.length := by
            have hh : k + 1 < as.length + 1 := hk
            omega
          have he : (a :: as).length - 1 - (k+1) = as.length - 1 - k := by
            simp only [List.length_cons]
            omega
          simp only [regrade, List.getD_cons_succ]
          rw [he, ih k hlt]

private theorem regrade_affineTail {K : Type*} [CommRing K]
    (d x a : K) (p : List K) :
    regrade d (affineTail (fun b c => b - x*c) a p) =
      affineTail (fun b c => b - (d*x)*c) (d^p.length*a) (regrade d p) := by
  induction p generalizing a with
  | nil => simp only [affineTail, regrade, List.length_nil, pow_zero, one_mul]
  | cons b bs ih =>
      change (d^(affineTail (fun v w => v - x*w) b bs).length * (a-x*b)) ::
          regrade d (affineTail (fun v w => v - x*w) b bs) =
        (d^(bs.length+1)*a - (d*x)*(d^bs.length*b)) ::
          affineTail (fun v w => v - (d*x)*w) (d^bs.length*b) (regrade d bs)
      rw [affineTail_length, ih b, pow_succ]
      congr 1
      ring

private theorem regrade_scalarStep {K : Type*} [CommRing K] (d x : K) (p : List K) :
    regrade d (scalarStep x p) = scalarStep (d*x) (regrade d p) := by
  cases p with
  | nil => rfl
  | cons a as =>
      change (d^(affineTail (fun v w => v-x*w) a as).length * (-(x*a))) ::
          regrade d (affineTail (fun v w => v-x*w) a as) =
        (-((d*x)*(d^as.length*a))) ::
          affineTail (fun v w => v-(d*x)*w) (d^as.length*a) (regrade d as)
      rw [affineTail_length, regrade_affineTail, pow_succ]
      congr 1
      ring

/-- Two implementations of the same affine fold may observe a scaled pair
of clock lists. The sole scale then resides in the degree of each coefficient. -/
private theorem compare_affineFolds {A B J K : Type*} [CommRing K]
    (rA : A → K) (rB : B → K) (stepA : List A → J → List A) (stepB : List B → J → List B)
    (xA xB : J → K) (js : List J) (initA : List A) (initB : List B) (d : K)
    (oneA : initA.map rA = [1]) (oneB : initB.map rB = [1])
    (observeA : ∀ a j, j ∈ js → (stepA a j).map rA = scalarStep (xA j) (a.map rA))
    (observeB : ∀ b j, j ∈ js → (stepB b j).map rB = scalarStep (xB j) (b.map rB))
    (clock_scale : ∀ j ∈ js, xA j = d * xB j) :
    let a := js.foldl stepA initA
    let b := js.foldl stepB initB
    a.map rA = regrade d (b.map rB) ∧ a.length = 1 + js.length ∧ b.length = 1 + js.length := by
  dsimp only
  have ha := observe_fold (List.map rA) stepA (fun p j => scalarStep (xA j) p) js observeA initA
  have hb := observe_fold (List.map rB) stepB (fun p j => scalarStep (xB j) p) js observeB initB
  have hc := observe_fold (regrade d) (fun p j => scalarStep (xB j) p)
    (fun p j => scalarStep (xA j) p) js (fun p j hj => by
      rw [clock_scale j hj, regrade_scalarStep]) ([1] : List K)
  have hu : regrade d ([1] : List K) = [1] := by
    simp only [regrade, List.length_nil, pow_zero, one_mul]
  rw [oneA] at ha
  rw [oneB] at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, hb, hc, hu]
  · have h := congrArg List.length ha
    rw [List.length_map, scalarFold_length _ _ _ (by simp)] at h
    exact h
  · have h := congrArg List.length hb
    rw [List.length_map, scalarFold_length _ _ _ (by simp)] at h
    exact h

end RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead
#print axioms compare_affineFolds
end RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct
open IntegerPolyRootReplay.RationalResidue
open RKResearch.Certified.ObservedIndexedFold RKResearch.Certified.CenteredMoments
open ConstructorInternal (qscale qneg qsub qadd qmul vecAt vec)
open IntegerGuard (D Dlambda zd ld atClock zMul diffDen wDen spotDen weightDen)
open scoped BigOperators

private theorem eval_qscale {K : Type*} [Field K] [CharZero K]
    (a : ℚ) (p : QP) (y : K) :
    qEval (qscale a p) y = (a : K) * qEval p y := by
  by_cases ha : a = 0
  · subst a
    simp [qscale, qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner]
  · rw [qscale, ite_eq_right ha]
    induction p with
    | nil => simp [qEval, DirectedRatBox.ratHorner, DirectedRatBox.horner]
    | cons b bs ih =>
        change ((a*b : ℚ) : K) + y * qEval (bs.map (fun c => a*c)) y =
          (a : K) * ((b : K) + y * qEval bs y)
        rw [Rat.cast_mul, ih]
        ring

private theorem eval_qsub {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (a b : QP) :
    qEval (qsub a b) y = qEval a y - qEval b y := by
  simp only [qsub, qadd, eval_addQ root, qneg, eval_qscale, Rat.cast_neg, Rat.cast_one,
    neg_mul, one_mul, sub_eq_add_neg]

private theorem observe_Zstep {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (x : ZP) (p : List ZP) :
    (IntegerGuard.timesLinear x p).map (fun a => eval a y) =
      scalarStep (eval x y) (p.map (fun a => eval a y)) := by
  refine observe_affineStep (fun a => eval a y) (IntegerGuard.timesLinear x) []
    (fun a => scale (-1) (zMul x a)) (fun a b => sub a (zMul x b)) (eval x y)
    rfl (fun _ _ => rfl) ?_ ?_ p
  · intro a
    rw [eval_scale, zMul, eval_mulZ root]
    simp
  · intro a b
    rw [eval_sub, zMul, eval_mulZ root]

private theorem observe_Qstep {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (x : QP) (p : List QP) :
    (ConstructorInternal.timesLinear x p).map (fun a => qEval a y) =
      scalarStep (qEval x y) (p.map (fun a => qEval a y)) := by
  refine observe_affineStep (fun a => qEval a y) (ConstructorInternal.timesLinear x) []
    (fun a => qneg (qmul x a)) (fun a b => qsub a (qmul x b)) (qEval x y)
    rfl (fun _ _ => rfl) ?_ ?_ p
  · intro a
    simp only [qneg, eval_qscale, qmul, eval_mulQ root, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
  · intro a b
    rw [eval_qsub root, qmul, eval_mulQ root]

private theorem omit_rangeTen {A : Type*} (i : ℕ) (step : A → ℕ → A) (init : A) :
    (List.range 10).foldl (fun q j => if j = i then q else step q j) init =
      ((List.range 10).erase i).foldl step init := by
  have hp : (fun j : ℕ => decide (¬ j = i)) = (fun j : ℕ => j != i) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [List.foldl_ite_right, (List.nodup_range (n := 10)).erase_eq_filter i, hp]

private theorem nodal_compared {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5)
    (clock_scale : ∀ j : Fin 10,
      eval (atClock j.val) y = (D : K) * qEval (vecAt ConstructorInternal.clocks j.val) y) :
    let a := IntegerGuard.nodalNum i.val
    let b := ConstructorInternal.nodal i.val
    a.map (fun v => eval v y) = regrade (D : K) (b.map (fun v => qEval v y)) ∧
      a.length = 10 ∧ b.length = 10 := by
  let js := (List.range 10).erase i.val
  let fA (p : List ZP) j := IntegerGuard.timesLinear (atClock j) p
  let fB (p : List QP) j := ConstructorInternal.timesLinear (vecAt ConstructorInternal.clocks j) p
  have hA : IntegerGuard.nodalNum i.val = js.foldl fA [[1]] := by
    change (List.range 10).foldl (fun p j => if i.val = j then p else fA p j) [[1]] = _
    have hh (p : List ZP) (j : ℕ) :
        (if i.val = j then p else fA p j) = (if j = i.val then p else fA p j) := by
      by_cases h : j = i.val
      · subst j
        rfl
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
    simp only [hh]
    exact omit_rangeTen i.val fA [[1]]
  have hB : ConstructorInternal.nodal i.val = js.foldl fB [[1]] := omit_rangeTen i.val fB [[1]]
  have hOneA : ([[1]] : List ZP).map (fun v => eval v y) = [1] := by simp [eval]
  have hOneB : ([[1]] : List QP).map (fun v => qEval v y) = [1] := by
    rw [List.map_cons, List.map_nil, RationalResidue.eval_one]
  have hclock (j : ℕ) (hj : j ∈ js) :
      eval (atClock j) y = (D : K) * qEval (vecAt ConstructorInternal.clocks j) y :=
    clock_scale ⟨j, List.mem_range.mp (List.mem_of_mem_erase hj)⟩
  have both := compare_affineFolds (fun v => eval v y) (fun v => qEval v y) fA fB
    (fun j => eval (atClock j) y) (fun j => qEval (vecAt ConstructorInternal.clocks j) y)
    js [[1]] [[1]] (D : K) hOneA hOneB
    (fun p j _ => observe_Zstep root (atClock j) p)
    (fun p j _ => observe_Qstep root (vecAt ConstructorInternal.clocks j) p) hclock
  have hlen : js.length = 9 := by
    have hi : i.val < 10 := i.isLt.trans (by decide)
    change ((List.range 10).erase i.val).length = 9
    rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range]
  dsimp only at both
  rw [← hA, ← hB, hlen] at both
  exact both

private theorem eval_Q_zPowers {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (j : Fin 10) :
    qEval (vecAt ConstructorInternal.zPowers j.val) y = (qEval ConstructorInternal.z y)^j.val := by
  change qEval ((powerPrefix [1] [] (qmul ConstructorInternal.z) 9).getD j.val []) y = _
  exact (observe_powerPrefix (fun a => qEval a y) [1] [] (qmul ConstructorInternal.z)
    (qEval ConstructorInternal.z y) RationalResidue.eval_one
    (fun a => eval_mulQ root 28 ConstructorInternal.z a) 9).2 j.val
      (Nat.le_of_lt_succ j.isLt)

private theorem eval_Qmoment_sum {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (p : List QP) (len : p.length = 10) :
    qEval (ConstructorInternal.moment p) y =
      ∑ j : Fin 10, qEval (p.getD j.val []) y *
        (qEval ConstructorInternal.z y)^j.val / ((j.val + 1 : ℕ) : K) := by
  let step : QP → QP × ℕ → QP := fun a (v,j) =>
    qadd a (qscale (1 / ((j+1 : ℕ) : ℚ)) (qmul v (vecAt ConstructorInternal.zPowers j)))
  let term (a : QP) (j : ℕ) := qEval a y * qEval (vecAt ConstructorInternal.zPowers j) y /
    ((j+1 : ℕ) : K)
  have pay (a v : QP) (j : ℕ) : qEval (step a (v,j)) y = qEval a y + term v j := by
    dsimp only [step, term]
    rw [qadd, eval_addQ root, eval_qscale, qmul, eval_mulQ root,
      Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    simp only [div_eq_mul_inv, one_mul, mul_comm]
  have h := observe_foldl_zipIdx (fun a => qEval a y) step term pay [] p [] 0
  have h0 : qEval ([] : QP) y = 0 := rfl
  have hsum : qEval (ConstructorInternal.moment p) y =
      ∑ j : Fin p.length, term (p.getD j.val []) j.val := by
    change qEval ((p.zipIdx 0).foldl step []) y = _
    simpa only [h0, zero_add, Nat.zero_add] using h
  rw [hsum, len]
  refine Finset.sum_congr rfl ?_
  intro j _
  dsimp only [term]
  rw [eval_Q_zPowers root j]

private theorem eval_Zmoment_sum {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (p : List ZP) (len : p.length = 10) :
    eval (IntegerGuard.momentNum p) y =
      ∑ j : Fin 10, ((2520 / (j.val+1) : ℕ) : K) * (eval zd y)^j.val * eval (p.getD j.val []) y := by
  let f : ℕ → K := fun j => if j < 10 then eval (p.getD j []) y else 0
  let q : AddMonoidAlgebra K ℕ := AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset (Finset.range 10) f (by
      intro j hj
      by_cases h : j < 10
      · exact Finset.mem_range.mpr h
      · exact False.elim (hj (ite_eq_right h))))
  have hq (j : Fin 10) : q.coeff j.val = eval (p.getD j.val []) y := by
    simp only [q, Finsupp.onFinset_apply, f, ite_eq_left j.isLt]
  rw [IntegerGuard.eval_momentNum_read root p len q hq, finiteMonomialRead]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [hq j]

private theorem frac2520_table : ∀ j : Fin 10,
    (2520 / (j.val+1)) * (j.val+1) = (2520 : ℕ) := by decide +kernel

private theorem frac2520 {K : Type*} [Field K] [CharZero K] (j : Fin 10) :
    ((2520 / (j.val+1) : ℕ) : K) = 2520 / ((j.val+1 : ℕ) : K) := by
  have hz : ((j.val+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply (eq_div_iff hz).2
  have h := congrArg (fun n : ℕ => (n : K)) (frac2520_table j)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

private theorem map_listGetD {A K : Type*} (f : A → K) (p : List A) (j : ℕ) (default : A) :
    (p.map f).getD j (f default) = f (p.getD j default) := by
  induction p generalizing j with
  | nil => simp
  | cons a as ih =>
      cases j
      · simp only [List.map_cons, List.getD_cons_zero]
      · simp only [List.map_cons, List.getD_cons_succ, ih]

/-- This is the only outer-coefficient comparison needed for the old
constructor's actual moment code; both fold shapes are used as written. -/
private theorem eval_legacy_moment_scaled {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5)
    (z_scale : eval zd y = (D : K) * qEval ConstructorInternal.z y)
    (clock_scale : ∀ j : Fin 10,
      eval (atClock j.val) y = (D : K) * qEval (vecAt ConstructorInternal.clocks j.val) y) :
    eval (IntegerGuard.momentNum (IntegerGuard.nodalNum i.val)) y =
      (wDen : K) * qEval (ConstructorInternal.moment (ConstructorInternal.nodal i.val)) y := by
  let a := IntegerGuard.nodalNum i.val
  let b := ConstructorInternal.nodal i.val
  have ⟨cmp, ha, hb⟩ := nodal_compared root i clock_scale
  change a.map (fun v => eval v y) = regrade (D : K) (b.map (fun v => qEval v y)) at cmp
  change a.length = 10 at ha
  change b.length = 10 at hb
  have hread (j : Fin 10) :
      eval (a.getD j.val []) y = (D : K)^(9-j.val) * qEval (b.getD j.val []) y := by
    have h0a : eval ([] : ZP) y = 0 := rfl
    have h0b : qEval ([] : QP) y = 0 := rfl
    have hj : j.val < (b.map fun v => qEval v y).length := by
      rw [List.length_map, hb]
      exact j.isLt
    calc
      _ = (a.map fun v => eval v y).getD j.val 0 := by
        simpa only [h0a] using (map_listGetD (fun v => eval v y) a j.val []).symm
      _ = (regrade (D : K) (b.map fun v => qEval v y)).getD j.val 0 := by rw [cmp]
      _ = _ := by
        rw [regrade_coeff _ _ _ hj, List.length_map, hb]
        simpa only [h0b] using congrArg (fun v : K => (D : K)^(9-j.val)*v)
          (map_listGetD (fun v => qEval v y) b j.val [])
  change eval (IntegerGuard.momentNum a) y = (wDen : K) * qEval (ConstructorInternal.moment b) y
  rw [eval_Zmoment_sum root _ ha, eval_Qmoment_sum root _ hb, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hj : 9-j.val+j.val = 9 := by have h := j.isLt; omega
  have hw : (wDen : K) = 2520 * (D : K)^9 := by
    simp only [wDen, diffDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hread j, z_scale, mul_pow, frac2520 j, hw]
  calc
    _ = ((D : K)^(9-j.val) * (D : K)^j.val) *
        (2520 * (qEval (b.getD j.val []) y * (qEval ConstructorInternal.z y)^j.val /
          ((j.val+1 : ℕ) : K))) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by rw [← pow_add, hj]; ring

private theorem rangeMapAt {A : Type*} (n j : ℕ) (f : ℕ → A) (d : A) (hj : j < n) :
    ((List.range n).map f).toArray.getD j d = f j := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem vecAt_vec (n j : ℕ) (f : ℕ → QP) (hj : j < n) :
    vecAt (vec n f) j = f j := rangeMapAt n j f [] hj

private theorem legacy_L_slot (i : Fin 5) :
    vecAt ConstructorInternal.factorHeads.2 i.val =
      qadd (ConstructorInternal.moment (ConstructorInternal.nodal i.val))
        (qmul (qsub (vecAt ConstructorInternal.clocks i.val) (qscale (1/2) ConstructorInternal.z))
          lambdaSeed) := by
  let ns : Array (List QP) := ((List.range 5).map ConstructorInternal.nodal).toArray
  change vecAt (vec 5 (fun j => qadd
      (ConstructorInternal.moment (ns.getD j []))
      (qmul (qsub (vecAt ConstructorInternal.clocks j) (qscale (1/2) ConstructorInternal.z))
        lambdaSeed))) i.val = _
  rw [vecAt_vec _ _ _ i.isLt]
  have hns : ns.getD i.val [] = ConstructorInternal.nodal i.val :=
    rangeMapAt 5 i.val ConstructorInternal.nodal [] i.isLt
  rw [hns]

/-- The previously unchecked legacy link, separating exact clock observations
from the coefficient and finite-fold transport. -/
theorem eval_legacy_L_eq_weightNum_fraction_of_clock_scales
    {K : Type*} [Field K] [CharZero K] {y : K} (root : eval P y = 0) (i : Fin 5)
    (z_scale : eval zd y = (D : K) * qEval ConstructorInternal.z y)
    (clock_scale : ∀ j : Fin 10,
      eval (atClock j.val) y = (D : K) * qEval (vecAt ConstructorInternal.clocks j.val) y) :
    qEval (vecAt ConstructorInternal.factorHeads.2 i.val) y =
      qEval (fractions weightDen (IntegerGuard.weightNum i.val)) y := by
  let x := qEval (vecAt ConstructorInternal.clocks i.val) y
  let z := qEval ConstructorInternal.z y
  let m := qEval (ConstructorInternal.moment (ConstructorInternal.nodal i.val)) y
  let l := qEval lambdaSeed y
  have hx : eval (atClock i.val) y = (D : K) * x :=
    clock_scale ⟨i.val, i.isLt.trans (by decide)⟩
  have hm : eval (IntegerGuard.momentNum (IntegerGuard.nodalNum i.val)) y = (wDen : K) * m :=
    eval_legacy_moment_scaled root i z_scale clock_scale
  have hl : eval ld y = (Dlambda : K) * l :=
    eval_clearDen Dlambda lambdaSeed y (denominator_dvd lambdaSeed)
  have hc (n : ℕ) : ((Int.ofNat n : ℤ) : K) = (n : K) := by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  have hn : (weightDen : K) ≠ 0 := by
    have hd : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
    have hd' : (Dlambda : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero _)
    have h2 : (2 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)
    have h2520 : (2520 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (2520 : ℕ) ≠ 0)
    simp only [weightDen, wDen, diffDen, spotDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_ne_zero (mul_ne_zero h2520 (pow_ne_zero _ hd)) (mul_ne_zero (mul_ne_zero h2 hd) hd')
  rw [eval_fractions, legacy_L_slot, qadd, eval_addQ root, qmul, eval_mulQ root,
    eval_qsub root, eval_qscale, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  apply (eq_div_iff hn).2
  change (m + (x - (1/2:K)*z)*l) * (weightDen : K) = eval (IntegerGuard.weightNum i.val) y
  rw [IntegerGuard.weightNum, eval_add, eval_scale (Int.ofNat spotDen),
    eval_scale (Int.ofNat wDen), zMul, eval_mulZ root, eval_sub, eval_scale (2 : ℤ),
    hc spotDen, hc wDen, show ((2 : ℤ) : K) = 2 from hc 2, hm, hx, z_scale, hl]
  simp only [weightDen, spotDen, Nat.cast_mul, Nat.cast_ofNat]
  ring

end RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

open IntegerPolyRootReplay IntegerPolyRootReplay.RationalResidue
open ConstructorInternal (qsub vecAt)
open IntegerGuard (D atClock ad md zd weightDen)

private theorem legacy_z_scale {K : Type*} [Field K] [CharZero K] (y : K) :
    eval zd y = (D : K) * qEval ConstructorInternal.z y := by
  change eval (clearDen D [0,1/13]) y = (D : K) * qEval ([0,1/13] : QP) y
  refine eval_clearDen _ _ _ ?_
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact one_dvd _
  · change (1/13 : ℚ).den ∣ denominator ([1/13] ++ aSeed ++ mSeed)
    exact denominator_dvd _ _ (by simp)

private theorem legacy_head_scale {K : Type*} [Field K] [CharZero K] (y : K) (j : Fin 5) :
    eval (atClock j.val) y = (D : K) * qEval (vecAt ConstructorInternal.clocks j.val) y := by
  have hc (n : ℕ) : eval ([Int.ofNat (n*D)] : ZP) y =
      (D : K) * qEval ([(n : ℚ)] : QP) y := by
    have hcast (n : ℕ) : ((Int.ofNat n : ℤ) : K) = (n : K) := by
      rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    change ((Int.ofNat (n*D) : ℤ) : K) + y*0 = (D : K)*(((n : ℚ) : K) + y*0)
    simp only [hcast, Nat.cast_mul, Rat.cast_natCast, mul_zero, add_zero]
    exact mul_comm (n : K) (D : K)
  have ha : eval ad y = (D : K) * qEval aSeed y := by
    change eval (clearDen D aSeed) y = _
    refine eval_clearDen _ _ _ ?_
    intro q hq
    change q.den ∣ denominator ([1/13] ++ aSeed ++ mSeed)
    exact denominator_dvd _ _ (by simp [hq])
  have hm : eval md y = (D : K) * qEval mSeed y := by
    change eval (clearDen D mSeed) y = _
    refine eval_clearDen _ _ _ ?_
    intro q hq
    change q.den ∣ denominator ([1/13] ++ aSeed ++ mSeed)
    exact denominator_dvd _ _ (by simp [hq])
  fin_cases j
  · change eval ([Int.ofNat D] : ZP) y = (D : K) * qEval ([1] : QP) y
    simpa only [one_mul, Nat.cast_one] using hc 1
  · exact hc 4
  · exact hc 7
  · exact ha
  · exact hm

private theorem legacy_clock_mirror {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (j : Fin 5) :
    qEval (vecAt ConstructorInternal.clocks (9-j.val)) y =
      qEval ConstructorInternal.z y - qEval (vecAt ConstructorInternal.clocks j.val) y := by
  have h : vecAt ConstructorInternal.clocks (9-j.val) =
      qsub ConstructorInternal.z (vecAt ConstructorInternal.clocks j.val) := by
    fin_cases j <;> rfl
  rw [h, eval_qsub root]

private theorem legacy_clock_scale {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (j : Fin 10) :
    eval (atClock j.val) y = (D : K) * qEval (vecAt ConstructorInternal.clocks j.val) y := by
  by_cases hj : j.val < 5
  · exact legacy_head_scale y ⟨j.val,hj⟩
  · let k : Fin 5 := ⟨9-j.val, by have h := j.isLt; omega⟩
    have hk : 9-k.val = j.val := by
      change 9-(9-j.val) = j.val
      have h := j.isLt
      omega
    rw [← hk, IntegerGuard.eval_atClock_reflected y k, legacy_clock_mirror root k,
      legacy_z_scale y, legacy_head_scale y k]
    ring

/-- Both implementations read the same pre-derivative weight factor at any
selector root. No nonzero factor or selected real root is assumed. -/
theorem eval_legacy_L_eq_weightNum_fraction
    {K : Type*} [Field K] [CharZero K] {y : K} (root : eval P y = 0) (i : Fin 5) :
    qEval (vecAt ConstructorInternal.factorHeads.2 i.val) y =
      qEval (fractions weightDen (IntegerGuard.weightNum i.val)) y :=
  eval_legacy_L_eq_weightNum_fraction_of_clock_scales root i
    (legacy_z_scale y) (legacy_clock_scale root)

#print axioms eval_legacy_L_eq_weightNum_fraction

end RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

namespace RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead

open IntegerPolyRootReplay IntegerPolyRootReplay.ClearedProduct
open IntegerPolyRootReplay.RationalResidue
open ConstructorInternal (qadd qmul qneg qsub qscale vec vecAt)
open IntegerGuard (D atClock ad)

private theorem eval_constructor_read {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (p : List QP) (x : QP) :
    qEval (ConstructorInternal.read p x) y =
      DirectedRatBox.horner (p.map (fun c => qEval c y)) (qEval x y) := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    change qEval (qadd a (qmul x (ConstructorInternal.read as x))) y =
      qEval a y + qEval x y * DirectedRatBox.horner (as.map (fun c => qEval c y)) (qEval x y)
    simp only [qadd, eval_addQ root, qmul, eval_mulQ root, ih]

private theorem horner_affineTail {K : Type*} [CommRing K] (x z a : K) (as : List K) :
    DirectedRatBox.horner (affineTail (fun b c => b - x*c) a as) z =
      DirectedRatBox.horner (a :: as) z - x * DirectedRatBox.horner as z := by
  induction as generalizing a with
  | nil => simp only [affineTail, DirectedRatBox.horner, mul_zero, add_zero, sub_zero]
  | cons b bs ih =>
    simp only [affineTail, DirectedRatBox.horner, ih b]
    ring

private theorem horner_scalarStep {K : Type*} [CommRing K] (x z : K) (p : List K) :
    DirectedRatBox.horner (scalarStep x p) z = DirectedRatBox.horner p z * (z-x) := by
  cases p with
  | nil => simp only [scalarStep, DirectedRatBox.horner, zero_mul]
  | cons a as =>
    simp only [scalarStep, horner_affineTail, DirectedRatBox.horner]
    ring

/-- The literal stage-clock Horner read is the product over the omitted list.
    This uses the old affine fold, not a residue equality tested at a real point. -/
private theorem eval_legacy_nodal_read {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : ℕ) (x : QP) :
    qEval (ConstructorInternal.read (ConstructorInternal.nodal i) x) y =
      (((List.range 10).erase i).map (fun j =>
        qEval x y - qEval (vecAt ConstructorInternal.clocks j) y)).prod := by
  let js := (List.range 10).erase i
  let step (p : List QP) (j : ℕ) :=
    ConstructorInternal.timesLinear (vecAt ConstructorInternal.clocks j) p
  let f (j : ℕ) := qEval x y - qEval (vecAt ConstructorInternal.clocks j) y
  have hstep (p : List QP) (j : ℕ) :
      qEval (ConstructorInternal.read (step p j) x) y =
        qEval (ConstructorInternal.read p x) y * f j := by
    dsimp only [step, f]
    rw [eval_constructor_read root, observe_Qstep root, horner_scalarStep,
      ← eval_constructor_read root]
  have hf := observe_fold (fun p => qEval (ConstructorInternal.read p x) y)
    step (fun a j => a * f j) js (fun p j _ => hstep p j) ([[1]] : List QP)
  have hOne : qEval (ConstructorInternal.read [[1]] x) y = 1 := by
    rw [eval_constructor_read root]
    simp only [List.map_cons, List.map_nil, RationalResidue.eval_one,
      DirectedRatBox.horner, mul_zero, add_zero]
  have hn : ConstructorInternal.nodal i = js.foldl step [[1]] :=
    omit_rangeTen i step [[1]]
  rw [hn, hf, hOne]
  exact (List.prod_eq_foldl.trans List.foldl_map).symm

private theorem legacy_D_slot (i : Fin 5) :
    vecAt ConstructorInternal.factorHeads.1 i.val =
      ConstructorInternal.read (ConstructorInternal.nodal i.val)
        (vecAt ConstructorInternal.clocks i.val) := by
  let ns : Array (List QP) := ((List.range 5).map ConstructorInternal.nodal).toArray
  change vecAt (vec 5 (fun j => ConstructorInternal.read (ns.getD j [])
      (vecAt ConstructorInternal.clocks j))) i.val = _
  rw [vecAt_vec _ _ _ i.isLt]
  have hns : ns.getD i.val [] = ConstructorInternal.nodal i.val :=
    rangeMapAt 5 i.val ConstructorInternal.nodal [] i.isLt
  rw [hns]

private theorem diffNum_erase (i : ℕ) :
    IntegerGuard.diffNum i =
      IntegerGuard.zProd (((List.range 10).erase i).map (fun j => sub (atClock i) (atClock j))) := by
  unfold IntegerGuard.diffNum
  apply congrArg IntegerGuard.zProd
  rw [(List.nodup_range (n := 10)).erase_eq_filter, ← List.filterMap_eq_map',
    List.filterMap_filter]
  apply congrArg (fun f : ℕ → Option ZP => (List.range 10).filterMap f)
  funext j
  by_cases h : j = i
  · subst j
    simp
  · have hi : i ≠ j := Ne.symm h
    simp [h, hi]

/-- The cleared stored difference is the actual legacy nodal derivative
    times the ninth power of the common clock denominator. -/
theorem eval_legacy_diff_scaled {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) (i : Fin 5) :
    eval (IntegerGuard.diffNum i.val) y =
      (IntegerGuard.diffDen : K) * qEval (vecAt ConstructorInternal.factorHeads.1 i.val) y := by
  let js := (List.range 10).erase i.val
  let x (j : ℕ) := qEval (vecAt ConstructorInternal.clocks j) y
  have hi : i.val < 10 := i.isLt.trans (by decide)
  have hlen : js.length = 9 := by
    change ((List.range 10).erase i.val).length = 9
    rw [List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range]
  have hmap :
      js.map (fun j => eval (sub (atClock i.val) (atClock j)) y) =
        js.map (fun j => (D : K) * (x i.val - x j)) := by
    apply List.map_congr_left
    intro j hj
    have hj' : j < 10 := List.mem_range.mp (List.mem_of_mem_erase hj)
    rw [eval_sub, legacy_clock_scale root ⟨i.val, hi⟩, legacy_clock_scale root ⟨j, hj'⟩]
    change (D : K)*x i.val - (D : K)*x j = (D : K)*(x i.val-x j)
    ring
  rw [legacy_D_slot, eval_legacy_nodal_read root, diffNum_erase, IntegerGuard.zProd,
    eval_prodZ root]
  change ((js.map (fun j => sub (atClock i.val) (atClock j))).map (fun p => eval p y)).prod =
    (IntegerGuard.diffDen : K) * (js.map (fun j => x i.val - x j)).prod
  simp only [List.map_map, Function.comp_def]
  rw [hmap, List.prod_map_mul, List.map_const', List.prod_replicate, hlen,
    IntegerGuard.diffDen, Nat.cast_pow]

private theorem eval_rat_const {K : Type*} [Field K] (q : ℚ) (y : K) :
    qEval [q] y = (q : K) := by
  change (q : K) + y*0 = (q : K)
  simp only [mul_zero, add_zero]

private theorem eval_int_const {K : Type*} [CommRing K] (n : ℤ) (y : K) :
    eval [n] y = (n : K) := by
  change (n : K) + y*0 = (n : K)
  simp only [mul_zero, add_zero]

private theorem eval_legacy_ell {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    qEval ConstructorInternal.ell y = (17/6 : K) * qEval aSeed y - 9 := by
  simp only [ConstructorInternal.ell, eval_qsub root, eval_qscale, eval_rat_const,
    Rat.cast_div, Rat.cast_ofNat]

private theorem eval_legacy_delta_factored {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    qEval ConstructorInternal.deltaNumerator y =
      -(9/5 : K) * ((qEval aSeed y - 1) * (qEval aSeed y - 4) * (qEval aSeed y - 7)) := by
  have hneg (p : QP) : qEval (qneg p) y = -qEval p y := by
    simp only [qneg, eval_qscale, Rat.cast_neg, Rat.cast_one, neg_mul, one_mul]
  simp only [ConstructorInternal.deltaNumerator, hneg, qadd, eval_addQ root, qmul,
    eval_mulQ root, eval_constructor_read root, ConstructorInternal.f, ConstructorInternal.h,
    eval_legacy_ell root, List.map_cons, List.map_nil, eval_rat_const, DirectedRatBox.horner,
    Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, mul_zero, add_zero]
  ring

/-- The same integer cubic consumed by the terminal exporter, with no
    division and no assumption about nonzero clocks or factors. -/
theorem eval_deltaNum_factored {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    eval IntegerGuard.deltaNum y =
      -54 * ((eval ad y - (D : K)) * (eval ad y - 4*(D : K)) * (eval ad y - 7*(D : K))) := by
  simp only [IntegerGuard.deltaNum, IntegerGuard.ellNum, eval_sub, eval_add, eval_scale,
    IntegerGuard.zMul, eval_mulZ root, eval_int_const, Int.cast_neg, Int.cast_ofNat,
    Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  push_cast
  ring

private theorem legacy_a_scale {K : Type*} [Field K] [CharZero K] (y : K) :
    eval ad y = (D : K) * qEval aSeed y := legacy_head_scale y (3 : Fin 5)

/-- Restore the two remaining actual scalar factors without inverting
    either factor. The shape of the integer cubic is paid separately. -/
theorem eval_legacy_ell_delta_scaled {K : Type*} [Field K] [CharZero K] {y : K}
    (root : eval P y = 0) :
    eval IntegerGuard.ellNum y = (6*(D : K)) * qEval ConstructorInternal.ell y ∧
    eval IntegerGuard.deltaNum y = (30*(D : K)^3) * qEval ConstructorInternal.deltaNumerator y := by
  constructor
  · simp only [IntegerGuard.ellNum, eval_sub, eval_scale, eval_int_const,
      legacy_a_scale, eval_legacy_ell root, Int.cast_ofNat, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat]
    push_cast
    ring
  · rw [eval_deltaNum_factored root, eval_legacy_delta_factored root, legacy_a_scale y]
    ring

#print axioms eval_legacy_diff_scaled
#print axioms eval_deltaNum_factored
#print axioms eval_legacy_ell_delta_scaled

end RKResearch.Certified.SDIRK8ACWordWitness.LegacyRead
