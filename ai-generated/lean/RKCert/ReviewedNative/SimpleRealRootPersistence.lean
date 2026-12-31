module
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKCert.ReviewedNative.SimpleRealRootPersistence
open Polynomial Filter Set
open scoped Topology

/-- Each simple real root has sign-changing brackets as small as desired.
Only the nonvanishing of the quotient at the root is used. -/
theorem simple_root_bracket (P : ℝ[X]) (hp : P≠0) (hn : P.roots.Nodup)
    (r : ℝ) (hr : P.IsRoot r) :
    ∃ ε>0, ∀ a b : ℝ, r-ε<a → a<r → r<b → b<r+ε →
      P.eval a*P.eval b<0 := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hr
  have hQr : Q.eval r≠0 := by
    intro h
    obtain ⟨S,hS⟩ := dvd_iff_isRoot.mpr (show Q.IsRoot r from h)
    have hd : (X-C r)^2 ∣ P := ⟨S,by rw [hQ,hS,pow_two,mul_assoc]⟩
    have hm := (le_rootMultiplicity_iff hp).mpr hd
    have hcount := Multiset.nodup_iff_count_le_one.mp hn r
    rw [count_roots] at hcount
    omega
  have hcont : Continuous (fun x : ℝ => Q.eval r * Q.eval x) :=
    continuous_const.mul Q.continuous
  have hpos : 0<Q.eval r*Q.eval r := mul_self_pos.mpr hQr
  have hnb : {x : ℝ | 0<Q.eval r*Q.eval x} ∈ 𝓝 r :=
    (isOpen_Ioi.preimage hcont).mem_nhds hpos
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨ε,hε,?_⟩
  intro a b ha har hrb hb
  have ha' : a∈Metric.ball r ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr har)]
    linarith
  have hb' : b∈Metric.ball r ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hrb)]
    linarith
  have hap : 0<Q.eval r*Q.eval a := hball ha'
  have hbp : 0<Q.eval r*Q.eval b := hball hb'
  have hprod : 0<Q.eval a*Q.eval b := by
    rcases lt_or_gt_of_ne hQr with h | h
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right hap h.le) (neg_of_mul_pos_right hbp h.le)
    · exact mul_pos (pos_of_mul_pos_right hap h.le) (pos_of_mul_pos_right hbp h.le)
  rw [hQ,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_X,eval_C]
  rw [show (a-r)*Q.eval a*((b-r)*Q.eval b)=(a-r)*(b-r)*(Q.eval a*Q.eval b) by ring]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr har) (sub_pos.mpr hrb)) hprod

/-- A finite family of disjoint, zero-avoiding sign brackets persists
under any perturbation continuous at its fixed endpoints. -/
theorem preserve_brackets {ι : Type*} [Finite ι] {Y : Type*} [TopologicalSpace Y]
    (P : Y→ℝ[X]) (y : Y) (a b : ι→ℝ)
    (ab : ∀ i, a i<b i)
    (opp : ∀ i, (P y).eval (a i)*(P y).eval (b i)<0)
    (ha : ∀ i, ContinuousAt (fun t => (P t).eval (a i)) y)
    (hb : ∀ i, ContinuousAt (fun t => (P t).eval (b i)) y)
    (disj : ∀ i j, i≠j → Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
    (nozero : ∀ i, (0:ℝ)∉Ioo (a i) (b i)) :
    ∀ᶠ t in 𝓝 y, ∃ f : ι→ℝ, Function.Injective f ∧
      ∀ i, f i∈Ioo (a i) (b i) ∧ (P t).IsRoot (f i) ∧ f i≠0 := by
  classical
  have hsign : ∀ᶠ t in 𝓝 y, ∀ i, (P t).eval (a i)*(P t).eval (b i)<0 :=
    Filter.eventually_all.mpr (fun i => ((ha i).mul (hb i)).eventually_lt continuousAt_const (opp i))
  filter_upwards [hsign] with t ht
  have get (i : ι) : ∃ z : ℝ, z∈Ioo (a i) (b i) ∧ (P t).IsRoot z := by
    have hh := ht i
    have hz : (0:ℝ) ∈ (P t).eval '' Icc (a i) (b i) := by
      rcases (mul_neg_iff.mp hh) with h | h
      · exact intermediate_value_Icc' (ab i).le (P t).continuous.continuousOn ⟨h.2.le,h.1.le⟩
      · exact intermediate_value_Icc (ab i).le (P t).continuous.continuousOn ⟨h.1.le,h.2.le⟩
    obtain ⟨z,hz,he⟩ := hz
    change (P t).eval z = 0 at he
    have hleft : a i≠z := by intro h; rw [←h] at he; rw [he,zero_mul] at hh; exact lt_irrefl _ hh
    have hright : z≠b i := by intro h; rw [h] at he; rw [he,mul_zero] at hh; exact lt_irrefl _ hh
    exact ⟨z,⟨lt_of_le_of_ne hz.1 hleft,lt_of_le_of_ne hz.2 hright⟩,he⟩
  choose f hf using get
  refine ⟨f,?_,?_⟩
  · intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (disj i j hn) (hf i).1 (h ▸ (hf j).1)
  · intro i
    exact ⟨(hf i).1,(hf i).2,fun h=>nozero i (h ▸ (hf i).1)⟩

end RKCert.ReviewedNative.SimpleRealRootPersistence
