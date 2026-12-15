module

public import RKCert.ReviewedNative.Chronological.DIRKWordSixExit
public import RKCert.ReviewedNative.Chronological.DIRKWordSixMinor
public import RKCert.ReviewedNative.Chronological.DIRKDependentAffineSix

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

public section

namespace RKResearch.Certified.Graded.Chronological

open Module RKResearch
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

private theorem column_ne_zero {n : ℕ} (r : Fin n → Fin n → K)
    (ind : LinearIndependent K r) (j : Fin n) : (fun i => r i j) ≠ 0 := by
  intro zero
  let read : (Fin n → K) →ₗ[K] K := LinearMap.proj j
  have span : Submodule.span K (Set.range r) = ⊤ :=
    ind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,Module.finrank_fin_fun])
  have kill : Submodule.span K (Set.range r) ≤ read.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun zero i
  have eval := kill (show (Pi.single j (1 : K) : Fin n → K) ∈ Submodule.span K (Set.range r) from
    span.symm ▸ Submodule.mem_top)
  exact one_ne_zero (by simpa only [read,LinearMap.mem_ker,LinearMap.proj_apply,Pi.single_eq_same] using eval)

private theorem first_nonzero_entry {n : ℕ} (v : Fin n → K) (nonzero : v ≠ 0) :
    ∃ i, v i ≠ 0 ∧ ∀ k < i, v k = 0 := by
  classical
  let hits := Finset.univ.filter (fun i => v i ≠ 0)
  have nonempty : hits.Nonempty := by
    by_contra all
    apply nonzero
    funext i
    change v i = 0
    by_contra nz
    exact all ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩⟩
  have hm : hits.min' nonempty ∈ hits := Finset.min'_mem hits nonempty
  change hits.min' nonempty ∈ Finset.univ.filter (fun i => v i ≠ 0) at hm
  refine ⟨hits.min' nonempty,(Finset.mem_filter.mp hm).2,?_⟩
  intro k hk
  by_contra nz
  exact (not_le_of_gt hk) (Finset.min'_le hits k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩))

private theorem lower_sum_at_lead {n : ℕ} (B : Fin n → Fin n → K)
    (lower : ∀ i j, i < j → B i j = 0) (v : Fin n → K)
    (i : Fin n) (before : ∀ k < i, v k = 0) :
    (∑ l, B i l*v l) = B i i*v i := by
  rw [Finset.sum_eq_single i]
  · intro l _ ln
    rcases lt_or_gt_of_ne ln with lt | gt
    · rw [before l lt,mul_zero]
    · rw [lower i l gt,zero_mul]
  · simp

/-- Consecutive zero head reads make the clock advance exact. Once
two columns have the same first nonzero row at a nonzero clock,
their adjacent primitive equations cannot use the same diagonal. -/
private theorem paid_zero_runs {m : ℕ} (r B : Fin (m+2) → Fin (m+2) → K) (x : Fin (m+2) → K)
    (ind : LinearIndependent K r) (lower : ∀ i j, i < j → B i j = 0)
    (link : ∀ j : Fin (m+1), r 0 j.castSucc = 0 → r 0 j.succ = 0 →
      ∀ i, r i j.succ = x i*r i j.castSucc)
    (paid : ∀ j : Fin (m+2), r 0 j = 0 → ∀ i,
      ((j.val+2 : ℕ) : K)*(∑ l, B i l*r l j) = x i*r i j)
    (zeroHead : x 0 = 0 → ∀ i ≠ 0, x i ≠ 0) :
    (∀ j : Fin m, ¬
      (r 0 j.castSucc.castSucc = 0 ∧ r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
    (x 0 = 0 → ∀ j : Fin (m+1), ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) := by
  have conflict (j : Fin (m+1)) (z₀ : r 0 j.castSucc = 0) (z₁ : r 0 j.succ = 0)
      (i : Fin (m+2)) (live : r i j.castSucc ≠ 0) (before : ∀ k < i, r k j.castSucc = 0)
      (nz : x i ≠ 0) : False := by
    have linked := link j z₀ z₁
    have nextLive : r i j.succ ≠ 0 := linked i ▸ mul_ne_zero nz live
    have nextPrefix (k) (hk : k < i) : r k j.succ = 0 := by rw [linked,before k hk,mul_zero]
    let n : K := ((j.val+2 : ℕ) : K)
    have old : n*B i i = x i := by
      apply mul_right_cancel₀ live
      have e := paid j.castSucc z₀ i
      rw [lower_sum_at_lead B lower (fun l => r l j.castSucc) i before,←mul_assoc] at e
      exact e
    have grow : ((j.succ.val+2 : ℕ) : K) = n+1 := by
      simp only [Fin.val_succ,n,Nat.cast_add,Nat.cast_one]
      ring
    have next : (n+1)*B i i = x i := by
      apply mul_right_cancel₀ nextLive
      have e := paid j.succ z₁ i
      rwa [lower_sum_at_lead B lower (fun l => r l j.succ) i nextPrefix,←mul_assoc,grow] at e
    exact nz (by linear_combination n*next-(n+1)*old)
  constructor
  · intro j ⟨z₀,z₁,z₂⟩
    obtain ⟨i,hi,before⟩ := first_nonzero_entry _ (column_ne_zero r ind j.succ.castSucc)
    have e : r i j.succ.castSucc = x i*r i j.castSucc.castSucc := link j.castSucc z₀ z₁ i
    exact conflict j.succ z₁ z₂ i hi before (fun q => hi (by rw [e,q,zero_mul]))
  · intro h j ⟨z₀,z₁⟩
    obtain ⟨i,hi,before⟩ := first_nonzero_entry _ (column_ne_zero r ind j.castSucc)
    have ne : i ≠ 0 := fun eq => hi (eq.symm ▸ z₀)
    exact conflict j z₀ z₁ i hi before (zeroHead h i ne)


/-- Two distinct paid exact clock links cannot share a triangular
primitive. The first nonzero row of each input is forced onto the
unique zero clock. Compare their successors at the earliest later row. -/
private theorem two_exact_clock_links_impossible {n : ℕ}
    (B : Fin n → Fin n → K) (x v w : Fin n → K)
    (lower : ∀ i j, i < j → B i j = 0)
    (unique : ∀ i j, x i = 0 → x j = 0 → i = j)
    (a b : K) (ua : a ≠ 0) (ub : b ≠ 0) (distinct : a ≠ b)
    (vn : v ≠ 0) (wn : w ≠ 0) (xvn : x*v ≠ 0) (xwn : x*w ≠ 0)
    (av : ∀ i, a*(∑ l, B i l*v l) = x i*v i)
    (av' : ∀ i, (a+1)*(∑ l, B i l*(x*v) l) = x i*(x*v) i)
    (bw : ∀ i, b*(∑ l, B i l*w l) = x i*w i)
    (bw' : ∀ i, (b+1)*(∑ l, B i l*(x*w) l) = x i*(x*w) i) : False := by
  have diag (c : K) (z : Fin n → K) (i : Fin n) (live : z i ≠ 0)
      (before : ∀ j < i, z j = 0) (equation : c*(∑ l, B i l*z l) = x i*z i) :
      c*B i i = x i := by
    rw [lower_sum_at_lead B lower z i before,←mul_assoc] at equation
    exact mul_right_cancel₀ live equation
  have first_zero (c : K) (z : Fin n → K)
      (p₀ : ∀ i, c*(∑ l, B i l*z l) = x i*z i)
      (p₁ : ∀ i, (c+1)*(∑ l, B i l*(x*z) l) = x i*(x*z) i)
      (i : Fin n) (live : z i ≠ 0) (before : ∀ j < i, z j = 0) : x i = 0 := by
    by_contra nz
    have before' (j : Fin n) (lt : j < i) : (x*z) j = 0 := by
      rw [Pi.mul_apply,before j lt,mul_zero]
    have first := diag c z i live before (p₀ i)
    have next := diag (c+1) (x*z) i (mul_ne_zero nz live) before' (p₁ i)
    exact nz (by linear_combination c*next-(c+1)*first)
  obtain ⟨i,vi,vbefore⟩ := first_nonzero_entry v vn
  obtain ⟨j,wj,wbefore⟩ := first_nonzero_entry w wn
  have xi := first_zero a v av av' i vi vbefore
  have xj := first_zero b w bw bw' j wj wbefore
  have same := unique i j xi xj
  subst j
  obtain ⟨iv,vi',vb'⟩ := first_nonzero_entry (x*v) xvn
  obtain ⟨iw,wi',wb'⟩ := first_nonzero_entry (x*w) xwn
  have asym (c d : K) (f g : Fin n → K) (gAtZero : g i ≠ 0) (dNZ : d ≠ 0)
      (fPaid : ∀ k, c*(∑ l, B k l*f l) = x k*f k)
      (fPaid' : ∀ k, (c+1)*(∑ l, B k l*(x*f) l) = x k*(x*f) k)
      (gPaid : ∀ k, d*(∑ l, B k l*g l) = x k*g k)
      (k : Fin n) (live : (x*f) k ≠ 0) (fBefore : ∀ j < k, (x*f) j = 0)
      (gBefore : ∀ j ≤ k, (x*g) j = 0) : False := by
    let z (j : Fin n) := g i*f j-f i*g j
    have zBefore (j : Fin n) (lt : j < k) : z j = 0 := by
      by_cases ji : j = i
      · subst j
        dsimp only [z]
        ring
      · have nz : x j ≠ 0 := fun xz => ji (unique j i xz xi)
        have fz : f j = 0 := (mul_eq_zero.mp (fBefore j lt)).resolve_left nz
        have gz : g j = 0 := (mul_eq_zero.mp (gBefore j lt.le)).resolve_left nz
        simp [z,fz,gz]
    have kClock : x k ≠ 0 := fun hz => live (by simp [hz])
    have fLive : f k ≠ 0 := fun hz => live (by simp [hz])
    have gZero : g k = 0 := (mul_eq_zero.mp (gBefore k le_rfl)).resolve_left kClock
    have gSum : (∑ l, B k l*g l) = 0 := by
      have eq := gPaid k
      rw [gZero,mul_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left dNZ
    have comb : (∑ l, B k l*z l) =
        g i*(∑ l, B k l*f l)-f i*(∑ l, B k l*g l) := by
      simp only [z,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro l _ <;> ring
    rw [lower_sum_at_lead B lower z k zBefore] at comb
    simp only [z,gZero,gSum,mul_zero,sub_zero] at comb
    have fSum : (∑ l, B k l*f l) = B k k*f k := by
      apply mul_left_cancel₀ gAtZero
      linear_combination -comb
    have fEq := fPaid k
    rw [fSum,←mul_assoc] at fEq
    have first := mul_right_cancel₀ fLive fEq
    have next := diag (c+1) (x*f) k live fBefore (fPaid' k)
    exact kClock (by linear_combination c*next-(c+1)*first)
  rcases lt_trichotomy iv iw with lt | eq | gt
  · exact asym a b v w wj ub av av' bw iv vi' vb' (fun j h => wb' j (h.trans_lt lt))
  · subst iw
    have left := diag (a+1) (x*v) iv vi' vb' (av' iv)
    have right := diag (b+1) (x*w) iv wi' wb' (bw' iv)
    have nz : B iv iv ≠ 0 := by
      intro zero
      exact vi' (by simp [←left,zero])
    exact distinct (add_right_cancel (mul_right_cancel₀ nz (left.trans right.symm)))
  · exact asym b a w v vi ua bw bw' av iw wi' wb' (fun j h => vb' j (h.trans_lt gt))

/-- The four paid first-row reads, used by both affine branches. -/
@[expose] def six_head_minor (s : Fin 6 → K) (t : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i =>
    ![s i.succ.castSucc-t*s i.castSucc.castSucc,
      s i.succ.castSucc/((i.val+2 : ℕ) : K),
      s i.succ.succ/((i.val+3 : ℕ) : K),
      s i.succ.succ/(((i.val+2)*(i.val+3) : ℕ) : K)]

/-- Exact clock advances through a run of zero head entries force a
repeated primitive diagonal. All paid scan widths share this exclusion. -/
theorem centered_paid_zero_runs {m : ℕ}
    (r B : Fin (m+2) → Fin (m+2) → K) (x u : Fin (m+2) → K)
    (ind : LinearIndependent K r) (lower : ∀ i j, i < j → B i j = 0)
    (clock : ∀ i (j : Fin (m+1)), r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc))
    (center : ∀ i (j : Fin (m+2)), ((j.val+2 : ℕ) : K)*((∑ l, B i l*r l j)-u i*B 0 0*r 0 j) =
      x i*r i j-x 0*u i*r 0 j)
    (guard : ∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) :
    (∀ j : Fin m, ¬ (r 0 j.castSucc.castSucc = 0 ∧
      r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
    (x 0 = 0 → ∀ j : Fin (m+1), ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) := by
  let n (j : Fin (m+2)) : K := ((j.val+2 : ℕ) : K)
  have next (j : Fin (m+1)) (a : r 0 j.castSucc = 0) (b : r 0 j.succ = 0) (i : Fin (m+2)) :
      r i j.succ = x i*r i j.castSucc := by
    have eq : r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc) :=
      clock i j
    simpa only [a,b,mul_zero,sub_zero,add_zero] using eq
  have paid (j : Fin (m+2)) (z : r 0 j = 0) (i : Fin (m+2)) :
      n j*(∑ l, B i l*r l j) = x i*r i j := by
    have eq : n j*((∑ l, B i l*r l j)-u i*B 0 0*r 0 j) =
        x i*r i j-x 0*u i*r 0 j := center i j
    simpa only [z,mul_zero,sub_zero] using eq
  have zeroHead (h : x 0 = 0) (i : Fin (m+2)) (hi : i ≠ 0) : x i ≠ 0 := by
    intro q
    have nonzero : x 0*u i ≠ 0 := guard i hi q
    exact nonzero (by rw [h,zero_mul])
  exact paid_zero_runs r B x ind lower next paid zeroHead

private theorem centered_rows_opening {m : ℕ}
    (r B : Fin (m+2) → Fin (m+2) → K) (x u : Fin (m+2) → K)
    (ind : LinearIndependent K r) (lower : ∀ i j, i < j → B i j = 0)
    (clock : ∀ i (j : Fin (m+1)), r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc))
    (center : ∀ i (j : Fin (m+2)), ((j.val+2 : ℕ) : K)*((∑ l, B i l*r l j)-u i*B 0 0*r 0 j) =
      x i*r i j-x 0*u i*r 0 j)
    (guard : ∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) :
    (∀ j : Fin (m+2), let n : K := ((j.val+2 : ℕ) : K)
      (x 1-n*B 1 1)*r 1 j = (x 0*u 1+n*(B 1 0-u 1*B 0 0))*r 0 j) ∧
    (∀ j : Fin m, ¬ (r 0 j.castSucc.castSucc = 0 ∧
      r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
    (x 0 = 0 → ∀ j : Fin (m+1), ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) := by
  let n (j : Fin (m+2)) : K := ((j.val+2 : ℕ) : K)
  obtain ⟨noThree,noPair⟩ := centered_paid_zero_runs r B x u ind lower clock center guard
  let e := B 1 0-u 1*B 0 0
  have taps (j : Fin (m+2)) : (∑ l, B 1 l*r l j) = B 1 0*r 0 j+B 1 1*r 1 j := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    have z : (∑ l : Fin m, B 1 l.succ.succ*r l.succ.succ j) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      have lt : (1 : Fin (m+2)) < l.succ.succ := by
        simp only [Fin.lt_def, Fin.val_succ, Fin.val_one]
        omega
      rw [lower _ _ lt,zero_mul]
    rw [z,add_zero]
    rfl
  have affine (j : Fin (m+2)) :
      (x 1-n j*B 1 1)*r 1 j = (x 0*u 1+n j*e)*r 0 j := by
    have hh : n j*((∑ l, B 1 l*r l j)-u 1*B 0 0*r 0 j) =
        x 1*r 1 j-x 0*u 1*r 0 j := center 1 j
    rw [taps] at hh
    dsimp only [e]
    linear_combination -hh
  exact ⟨affine,noThree,noPair⟩

private theorem first_two_rows_independent {m : ℕ}
    (r : Fin (m+2) → Fin (m+2) → K) (ind : LinearIndependent K r) :
    LinearIndependent K (Fin.cases (r 0) (fun _ : Fin 1 => r 1)) := by
  let keep (j : Fin 2) : Fin (m+2) := ⟨j.val,by have := j.isLt; omega⟩
  have inj : Function.Injective keep := fun i j z => Fin.ext (congrArg (fun k : Fin (m+2) => k.val) z)
  have eq : r ∘ keep = Fin.cases (r 0) (fun _ : Fin 1 => r 1) := by
    funext j
    fin_cases j <;> rfl
  exact eq ▸ ind.comp keep inj

/-- The two leading rows of a centered paid scan give the same
affine relation in either stage orientation. A singular clock minor
excludes the dependent affine factors and both causal zero runs. -/
theorem six_centered_affine_opening {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 7 ≤ p)
    (r B : Fin 6 → Fin 6 → K) (x u : Fin 6 → K)
    (ind : LinearIndependent K r) (lower : ∀ i j, i < j → B i j = 0)
    (clock : ∀ i (j : Fin 5), r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc))
    (center : ∀ i (j : Fin 6), ((j.val+2 : ℕ) : K)*((∑ l, B i l*r l j)-u i*B 0 0*r 0 j) =
      x i*r i j-x 0*u i*r 0 j)
    (guard : ∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0)
    (singular : (six_head_minor (r 0) (x 0)).det = 0) :
    (∀ j : Fin 6, let n : K := ((j.val+2 : ℕ) : K)
      (x 1-n*B 1 1)*r 1 j = (x 0*u 1+n*(B 1 0-u 1*B 0 0))*r 0 j) ∧
    (∀ j : Fin 4, ¬ (r 0 j.castSucc.castSucc = 0 ∧
      r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
    (x 0 = 0 → ∀ j : Fin 5, ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) ∧
    x 1*(B 1 0-u 1*B 0 0)+x 0*u 1*B 1 1 ≠ 0 := by
  obtain ⟨affine,noThree,noPair⟩ := centered_rows_opening r B x u ind lower clock center guard
  refine ⟨affine,noThree,noPair,?_⟩
  intro dependent
  let e := B 1 0-u 1*B 0 0
  have independent := first_two_rows_independent r ind
  exact dependent_affine_six_impossible units hp (r 0) (r 1) independent (x 0) (u 1)
    (x 1) (B 1 1) e dependent (guard 1 (by decide)) noThree noPair affine (clock 1)
    singular

/-- The paid seven-input opening needs no incoming rank cap or minor.
Causality rules out the last dependent support by its two disjoint
exact clock links. -/
theorem seven_centered_affine_opening {p : ℕ}
    (units : ∀ n : ℕ, 0 < n → n ≤ p → (n : K) ≠ 0) (hp : 8 ≤ p)
    (r B : Fin 7 → Fin 7 → K) (x u : Fin 7 → K)
    (ind : LinearIndependent K r) (lower : ∀ i j, i < j → B i j = 0)
    (clock : ∀ i (j : Fin 6), r i j.succ = x i*r i j.castSucc+u i*(r 0 j.succ-x 0*r 0 j.castSucc))
    (center : ∀ i (j : Fin 7), ((j.val+2 : ℕ) : K)*((∑ l, B i l*r l j)-u i*B 0 0*r 0 j) =
      x i*r i j-x 0*u i*r 0 j)
    (guard : ∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0)
    (unique : ∀ i j, x i = 0 → x j = 0 → i = j) :
    (∀ j : Fin 7, let n : K := ((j.val+2 : ℕ) : K)
      (x 1-n*B 1 1)*r 1 j = (x 0*u 1+n*(B 1 0-u 1*B 0 0))*r 0 j) ∧
    (∀ j : Fin 5, ¬ (r 0 j.castSucc.castSucc = 0 ∧
      r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
    x 1*(B 1 0-u 1*B 0 0)+x 0*u 1*B 1 1 ≠ 0 := by
  obtain ⟨affine,noThree,_⟩ := centered_rows_opening (m:=5) r B x u ind lower clock center guard
  refine ⟨affine,noThree,?_⟩
  intro dependent
  have noTwo : ¬ (r 0 1 = 0 ∧ r 0 2 = 0 ∧ r 0 5 = 0 ∧ r 0 6 = 0) := by
    intro ⟨s₁,s₂,s₅,s₆⟩
    let v (i : Fin 7) := r i 1
    let w (i : Fin 7) := r i 5
    have vNext : x*v = fun i => r i 2 := by
      funext i
      have link : r i 2 = x i*r i 1+u i*(r 0 2-x 0*r 0 1) := clock i 1
      simpa only [v, Pi.mul_apply,s₁,s₂,mul_zero,sub_zero,add_zero] using link.symm
    have wNext : x*w = fun i => r i 6 := by
      funext i
      have link : r i 6 = x i*r i 5+u i*(r 0 6-x 0*r 0 5) := clock i 5
      simpa only [w, Pi.mul_apply,s₅,s₆,mul_zero,sub_zero,add_zero] using link.symm
    have paid (j : Fin 7) (z : r 0 j = 0) (i : Fin 7) :
        ((j.val+2 : ℕ) : K)*(∑ l, B i l*r l j) = x i*r i j := by
      simpa only [z,mul_zero,sub_zero] using center i j
    have av (i : Fin 7) : (3 : K)*(∑ l, B i l*v l) = x i*v i := paid 1 s₁ i
    have bw (i : Fin 7) : (7 : K)*(∑ l, B i l*w l) = x i*w i := paid 5 s₅ i
    have av' (i : Fin 7) : ((3 : K)+1)*(∑ l, B i l*(x*v) l) = x i*(x*v) i := by
      rw [vNext,show (3 : K)+1=4 by ring]
      exact paid 2 s₂ i
    have bw' (i : Fin 7) : ((7 : K)+1)*(∑ l, B i l*(x*w) l) = x i*(x*w) i := by
      rw [wNext,show (7 : K)+1=8 by ring]
      exact paid 6 s₆ i
    have dist : (3 : K) ≠ 7 := by
      intro e
      exact units 4 (by decide) (by omega) (by linear_combination -e)
    exact two_exact_clock_links_impossible B x v w lower unique 3 7
      (units 3 (by decide) (by omega)) (units 7 (by decide) (by omega)) dist
      (column_ne_zero r ind 1) (column_ne_zero r ind 5)
      (vNext.symm ▸ column_ne_zero r ind 2) (wNext.symm ▸ column_ne_zero r ind 6)
      av av' bw bw'
  exact dependent_affine_seven_impossible units hp (r 0) (r 1)
    (first_two_rows_independent r ind) (x 0) (u 1) (x 1) (B 1 1) (B 1 0-u 1*B 0 0)
    dependent (guard 1 (by decide)) noThree noTwo affine (clock 1)

/-- For a paid singular minor the actual common exit cannot have
dependent affine factors. The proof also supplies both causal zero
exclusions for this same scan. -/
theorem forward_word_six_dependent_affine_excluded_of_singular_minor {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ho : HasACWordOrder p A b) (hp : 7 ≤ p)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    let U := acWordZeroSpace A 6
    let f (j : Fin 7) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) (fun j => f j.castSucc) ((normalize U).comp (mat A)),
      let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
      let r (i j : Fin 6) := P j.castSucc i
      let x (i : Fin 6) := nodes A (C.label i)
      let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
      (Matrix.of fun j : Fin 4 =>
        ![r 0 j.succ.castSucc-x 0*r 0 j.castSucc.castSucc,
          r 0 j.succ.castSucc/((j.val+2 : ℕ) : K),
          r 0 j.succ.succ/((j.val+3 : ℕ) : K),
          r 0 j.succ.succ/(((j.val+2)*(j.val+3) : ℕ) : K)]).det = 0 →
      ∃ u : Fin 6 → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i*r i j+u i*(P j.succ 0-x 0*r 0 j)) ∧
        (∀ i j, n j*((∑ l, C.B i l*r l j)-u i*C.B 0 0*r 0 j) =
          x i*r i j-x 0*u i*r 0 j) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ j : Fin 4, ¬ (r 0 j.castSucc.castSucc = 0 ∧
          r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
        (x 0 = 0 → ∀ j : Fin 5, ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) ∧
        (x 1*(C.B 1 0-u 1*C.B 0 0)+x 0*u 1*C.B 1 1 = 0 → False) := by
  dsimp only
  intro C singular
  let r (i j : Fin 6) := normalize (acWordZeroSpace A 6)
    (nodes A ^ (j.val+1)) (C.label i)
  let x (i : Fin 6) := nodes A (C.label i)
  let P (i : Fin 6) (j : Fin 7) := normalize (acWordZeroSpace A 6)
    (nodes A ^ (j.val+1)) (C.label i)
  obtain ⟨u,w,_,u0,clock,_,center,guard⟩ := forward_word_six_common_exit ho hp cap C
  have clockHead (j : Fin 6) : w j = P 0 j.succ-x 0*r 0 j := by
    have eq : P 0 j.succ = x 0*r 0 j+u 0*w j := clock 0 j
    rw [u0,one_mul] at eq
    linear_combination -eq
  have advance (i j : Fin 6) :
      P i j.succ = x i*r i j+u i*(P 0 j.succ-x 0*r 0 j) := by
    rw [←clockHead]
    exact clock i j
  have units (j : ℕ) (pos : 0 < j) (pay : j ≤ p) : (j : K) ≠ 0 :=
    (ho.hasQuadratureOrder.isUnit pos pay).ne_zero
  obtain ⟨_,noThree,noPair,nondep⟩ := six_centered_affine_opening units hp r C.B x u
    C.independent C.weak (fun i j => advance i j.castSucc) center guard singular
  exact ⟨u,u0,advance,center,guard,noThree,noPair,nondep⟩

/-- The two dimension caps and the same native six-column scan
exclude the dependent affine factors. The surviving witness keeps
its centered and clock recurrences, not just its nonzero coupling. -/
theorem forward_word_six_dependent_affine_excluded {s p : ℕ}
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (ha : Matrix.IsLowerTriangular A) (ho : HasACWordOrder p A b) (hp : 7 ≤ p)
    (small : finrank K (acWordZeroSpace A 6) ≤ finrank K (acWordZeroSpace A 4) + 3)
    (cap : finrank K (acWordZeroSpace A 7) ≤ finrank K (acWordZeroSpace A 6) + 1) :
    let U := acWordZeroSpace A 6
    let f (j : Fin 7) := normalize U (nodes A ^ (j.val+1))
    ∀ C : WeakRowCompression (d:=5) (fun j => f j.castSucc) ((normalize U).comp (mat A)),
      let P (j : Fin 7) (i : Fin 6) := f j (C.label i)
      let r (i j : Fin 6) := P j.castSucc i
      let x (i : Fin 6) := nodes A (C.label i)
      let n (j : Fin 6) : K := ((j.val+2 : ℕ) : K)
      ∃ u : Fin 6 → K, u 0 = 1 ∧
        (∀ i j, P j.succ i = x i*r i j+u i*(P j.succ 0-x 0*r 0 j)) ∧
        (∀ i j, n j*((∑ l, C.B i l*r l j)-u i*C.B 0 0*r 0 j) =
          x i*r i j-x 0*u i*r 0 j) ∧
        (∀ i ≠ 0, x i = 0 → x 0*u i ≠ 0) ∧
        (∀ j : Fin 4, ¬ (r 0 j.castSucc.castSucc = 0 ∧
          r 0 j.succ.castSucc = 0 ∧ r 0 j.succ.succ = 0)) ∧
        (x 0 = 0 → ∀ j : Fin 5, ¬ (r 0 j.castSucc = 0 ∧ r 0 j.succ = 0)) ∧
        (x 1*(C.B 1 0-u 1*C.B 0 0)+x 0*u 1*C.B 1 1 = 0 → False) := fun C =>
  forward_word_six_dependent_affine_excluded_of_singular_minor ho hp cap C
    (forward_word_six_greedy_minor_of_dim_cap ha ho (by omega) small C)

end RKResearch.Certified.Graded.Chronological
