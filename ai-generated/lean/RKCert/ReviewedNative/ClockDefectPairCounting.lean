module

public import RKCert.ReviewedNative.PairFibreCounting
public import RKCert.ReviewedNative.QuadraticPairProjection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified
open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

private theorem other_trace_ne {l m : K[X]} (coprime : IsCoprime l m)
    {x : K} (root : l.eval x=0) : m.eval x≠0 := by
  intro bad
  obtain ⟨a,b,h⟩ := coprime
  have ev := congrArg (fun p : K[X] => p.eval x) h
  simp [root,bad] at ev

private noncomputable def fibreEquation (L A B : K) : K[X] := C L-C A*X-C B*X^2

private theorem fibreDegree (L A B : K) : (fibreEquation L A B).natDegree≤2 := by
  unfold fibreEquation
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

private theorem fibreNonzeroConst {L : K} (h : L≠0) (A B : K) :
    fibreEquation L A B≠0 := by
  intro bad
  have c := congrArg (fun p : K[X] => p.coeff 0) bad
  simp [fibreEquation, coeff_X_pow, h] at c

private theorem fibreNonzeroLeading (L A : K) {B : K} (h : B≠0) :
    fibreEquation L A B≠0 := by
  intro bad
  have c := congrArg (fun p : K[X] => p.coeff 2) bad
  simp [fibreEquation, coeff_C_mul, coeff_X_pow, h] at c

variable [DecidableEq K]

/-- The nonzero quadratic defect coefficient bounds each actual clock fibre by two. -/
theorem quadratic_clock_fibre_le_two (S : Finset (K×K)) (l a : K[X]) {B : K} (ng : B≠0)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2-B*v.2^2=0) (x : K) :
    (S.filter (fun v => x=v.1)).card≤2 := by
  let p := fibreEquation (l.eval x) (a.eval x) B
  refine (pair_fibre_card_le_natDegree S x p (fibreNonzeroLeading _ _ ng) ?_).trans
    (fibreDegree _ _ _)
  intro v hv eq
  change (fibreEquation (l.eval x) (a.eval x) B).eval v.2=0
  simpa [fibreEquation,eq] using curve v hv

private theorem two_from_affine (S : Finset (K×K)) (l m a d f : K[X])
    (coprime : IsCoprime l m)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2=0)
    (other : ∀ v∈S, m.eval v.1-d.eval v.1*v.2-f.eval v.1*v.2^2=0) (x : K) :
    (S.filter (fun v => x=v.1)).card≤2 := by
  let T := S.filter (fun v => x=v.1)
  change T.card≤2
  by_cases empty : T.card=0
  · simp [empty]
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨vS,vx⟩ := Finset.mem_filter.mp (show v∈T from hv)
  by_cases az : a.eval x=0
  · have lx : l.eval x=0 := by simpa [←vx,az] using curve v vS
    have mx : m.eval x≠0 := other_trace_ne coprime lx
    let p := fibreEquation (m.eval x) (d.eval x) (f.eval x)
    refine (pair_fibre_card_le_natDegree S x p (fibreNonzeroConst mx _ _) ?_).trans
      (fibreDegree _ _ _)
    intro w hw eq
    change (fibreEquation (m.eval x) (d.eval x) (f.eval x)).eval w.2=0
    simpa [fibreEquation,eq] using other w hw
  · let p := C (l.eval x)-C (a.eval x)*X
    have nonzero : p≠0 := by
      intro bad
      have c := congrArg (fun p : K[X] => p.coeff 1) bad
      simp [p,az] at c
    have degree : p.natDegree≤1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    refine (pair_fibre_card_le_natDegree S x p nonzero ?_).trans (degree.trans (by decide))
    intro w hw eq
    change (C (l.eval x)-C (a.eval x)*X).eval w.2=0
    simpa [eq] using curve w hw

/-- With the quartic's pure quadratic defect coefficient absent, ten
distinct common pairs already contradict the two trace degree budgets.
This eliminates the bad leading coefficient without a splitting field. -/
theorem affine_clock_pairs_card_le_nine
    (S : Finset (K×K)) (l m a d f : K[X])
    (hl : l.natDegree=4) (hm : m.natDegree≤3) (ha : a.natDegree≤2)
    (hd : d.natDegree≤3) (hf : f.natDegree≤1)
    (coprime : IsCoprime l m) (squarefree : Squarefree l)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2=0)
    (other : ∀ v∈S, m.eval v.1-d.eval v.1*v.2-f.eval v.1*v.2^2=0) :
    S.card≤9 := by
  have fibres := two_from_affine S l m a d f coprime curve other
  have ln : l≠0 := by intro z; rw [z,natDegree_zero] at hl; omega
  by_cases az : a=0
  · have lread (v) (hv : v∈S) : l.IsRoot v.1 := by
      simpa [az] using curve v hv
    have pnonzero : l^2≠0 := pow_ne_zero _ ln
    have proj := pair_clock_multiset_le_roots S (l^2) pnonzero fibres
      (fun v hv => by change (l^2).eval v.1=0; simp [show l.eval v.1=0 from lread v hv])
      (fun v hv _ _ _ _ => (le_rootMultiplicity_iff pnonzero).mpr
        (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (lread v hv)) 2))
    have card := Multiset.card_le_card proj
    rw [Multiset.card_map,←Finset.card_def] at card
    have degree := card_roots' (l^2)
    rw [natDegree_pow,hl] at degree
    omega
  · let p := a^2*m-a*l*d-f*l^2
    have nonzero : p≠0 := affine_pair_projection_ne_zero l m a d f az (by omega) coprime squarefree
    have paid (v) (hv : v∈S) : p.IsRoot v.1 := by
      change p.eval v.1=0
      simp only [p,eval_sub,eval_mul,eval_pow]
      linear_combination (a.eval v.1)^2*other v hv-
        (a.eval v.1*d.eval v.1+f.eval v.1*(l.eval v.1+a.eval v.1*v.2))*curve v hv
    have double (v) (hv : v∈S) (w) (hw : w∈S) (same : v.1=w.1) (diff : v.2≠w.2) :
        2≤rootMultiplicity v.1 p := by
      have cv := curve v hv
      have cw := curve w hw
      rw [←same] at cw
      have z : a.eval v.1*(v.2-w.2)=0 := by linear_combination cw-cv
      have ae : a.eval v.1=0 := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr diff)
      have le : l.eval v.1=0 := by simpa [ae] using cv
      obtain ⟨e,he⟩ := dvd_iff_isRoot.mpr ae
      obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr le
      apply (le_rootMultiplicity_iff nonzero).mpr
      refine ⟨e^2*m-e*b*d-f*b^2,?_⟩
      dsimp [p]
      rw [he,hb]
      ring
    have proj := pair_clock_multiset_le_roots S p nonzero fibres paid double
    have card := Multiset.card_le_card proj
    rw [Multiset.card_map,←Finset.card_def] at card
    have top : p.natDegree≤9 := by
      dsimp [p]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
        · exact natDegree_mul_le.trans (by
            have t := natDegree_mul_le (p:=a) (q:=l)
            omega)
      · exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
    exact card.trans ((card_roots' p).trans top)

/-- The true quadratic branch assigns a clock root to each pair and a
double root whenever two distinct defects occur at that clock. -/
theorem quadratic_clock_projection
    (S : Finset (K×K)) (l a r₀ r₁ : K[X]) (B : K) (ng : B≠0)
    (hq : C B*r₀^2-a*r₀*r₁-l*r₁^2≠0)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2-B*v.2^2=0)
    (linear : ∀ v∈S, r₀.eval v.1+r₁.eval v.1*v.2=0) :
    S.val.map Prod.fst≤(C B*r₀^2-a*r₀*r₁-l*r₁^2).roots := by
  refine pair_clock_multiset_le_roots S _ hq (quadratic_clock_fibre_le_two S l a ng curve) ?_ ?_
  · intro v hv
    exact quadratic_pair_projection_eval l a r₀ r₁ B v.1 v.2 (curve v hv) (linear v hv)
  · intro v hv w hw same diff
    have eu := linear v hv
    have ev := linear w hw
    rw [←same] at ev
    have pp : r₁.eval v.1*(v.2-w.2)=0 := by linear_combination eu-ev
    have h₁ := (mul_eq_zero.mp pp).resolve_right (sub_ne_zero.mpr diff)
    have h₀ : r₀.eval v.1=0 := by simpa [h₁] using eu
    exact (le_rootMultiplicity_iff hq).mpr (quadratic_pair_projection_double l a r₀ r₁ B v.1 h₀ h₁)

/-- Once the degree budget is attained, any zero of both linear
remainders is occupied by exactly two physical pairs. -/
theorem two_pairs_at_remainder_zero
    (S : Finset (K×K)) (l a r₀ r₁ : K[X]) (B x : K) (ng : B≠0)
    (hq : C B*r₀^2-a*r₀*r₁-l*r₁^2≠0)
    (degree : (C B*r₀^2-a*r₀*r₁-l*r₁^2).natDegree≤S.card)
    (curve : ∀ v∈S, l.eval v.1-a.eval v.1*v.2-B*v.2^2=0)
    (linear : ∀ v∈S, r₀.eval v.1+r₁.eval v.1*v.2=0)
    (r₀zero : r₀.eval x=0) (r₁zero : r₁.eval x=0) :
    (S.filter (fun v => x=v.1)).card=2 := by
  have proj := quadratic_clock_projection S l a r₀ r₁ B ng hq curve linear
  have equal := pair_clock_multiset_eq_roots_of_degree_cap S _ proj degree
  have least := (le_rootMultiplicity_iff hq).mpr
    (quadratic_pair_projection_double l a r₀ r₁ B x r₀zero r₁zero)
  rw [←count_roots,←equal,Multiset.count_map,←Finset.filter_val,←Finset.card_def] at least
  exact le_antisymm (quadratic_clock_fibre_le_two S l a ng curve x) least

end RKResearch.Certified
