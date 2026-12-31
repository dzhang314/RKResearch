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

private theorem finite_positive_lower {ι : Type*} [Finite ι] (f : ι→ℝ)
    (hf : ∀ i,0<f i) : ∃ ε>0,∀ i,ε≤f i := by
  classical
  letI := Fintype.ofFinite ι
  let s : Finset ℝ := insert 1 (Finset.univ.image f)
  have hs : s.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hpos (z : ℝ) (hz : z∈s) : 0<z := by
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]; norm_num
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hf i
  refine ⟨s.min' hs,hpos _ (Finset.min'_mem _ _),?_⟩
  intro i
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

/-- All simple nonzero roots in an injective finite family admit
pairwise disjoint brackets which avoid zero. -/
theorem finite_simple_brackets {ι : Type*} [Finite ι] (P : ℝ[X])
    (hp : P≠0) (hn : P.roots.Nodup) (r : ι→ℝ)
    (hi : Function.Injective r) (hr : ∀ i,P.IsRoot (r i))
    (h0 : ∀ i,r i≠0) :
    ∃ ε>0, (∀ i,P.eval (r i-ε)*P.eval (r i+ε)<0) ∧
      (∀ i, (0:ℝ)∉Ioo (r i-ε) (r i+ε)) ∧
      (∀ i j,i≠j→Disjoint (Ioo (r i-ε) (r i+ε)) (Ioo (r j-ε) (r j+ε))) := by
  classical
  choose δ hδ hs using fun i => simple_root_bracket P hp hn (r i) (hr i)
  obtain ⟨a,ha,ha'⟩ := finite_positive_lower δ hδ
  obtain ⟨b,hb,hb'⟩ := finite_positive_lower (fun i => |r i|) (fun i=>abs_pos.mpr (h0 i))
  let dist : ι×ι→ℝ := fun ij => if ij.1=ij.2 then 1 else |r ij.1-r ij.2|
  have hdist (ij : ι×ι) : 0<dist ij := by
    unfold dist
    split
    · norm_num
    · exact abs_pos.mpr (sub_ne_zero.mpr (fun h=> ‹ij.1≠ij.2› (hi h)))
  obtain ⟨c,hc,hc'⟩ := finite_positive_lower dist hdist
  let ε := min a (min b c)/3
  have he : 0<ε := div_pos (lt_min ha (lt_min hb hc)) (by norm_num)
  have hεa : ε<a := by
    dsimp [ε]; linarith [min_le_left a (min b c)]
  have hεb : ε<b := by
    dsimp [ε]; linarith [(min_le_right a (min b c)).trans (min_le_left b c)]
  have hεc : 2*ε<c := by
    dsimp [ε]; linarith [(min_le_right a (min b c)).trans (min_le_right b c)]
  refine ⟨ε,he,?_,?_,?_⟩
  · intro i
    have hh := hεa.trans_le (ha' i)
    exact hs i _ _ (by linarith) (by linarith) (by linarith) (by linarith)
  · intro i h
    have hh := hεb.trans_le (hb' i)
    have hz := h.1
    have hz' := h.2
    rcases le_or_gt 0 (r i) with h | h
    · rw [abs_of_nonneg h] at hh; linarith
    · rw [abs_of_neg h] at hh; linarith
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hh := hc' (i,j)
    simp [dist,hij] at hh
    have ha1 := hzi.1
    have ha2 := hzi.2
    have hb1 := hzj.1
    have hb2 := hzj.2
    rcases le_or_gt 0 (r i-r j) with h | h
    · rw [abs_of_nonneg h] at hh; linarith
    · rw [abs_of_neg h] at hh; linarith

/-- All roots of a finite simple nonzero real family survive perturbation
inside fixed bounded intervals. -/
theorem preserve_simple_roots {ι : Type*} [Finite ι] {Y : Type*} [TopologicalSpace Y]
    (P : Y→ℝ[X]) (y : Y) (r : ι→ℝ)
    (hp : P y≠0) (hn : (P y).roots.Nodup)
    (hi : Function.Injective r) (hr : ∀ i,(P y).IsRoot (r i)) (h0 : ∀ i,r i≠0)
    (hc : ∀ x : ℝ,ContinuousAt (fun t => (P t).eval x) y) :
    ∃ ε>0, ∀ᶠ t in 𝓝 y, ∃ f : ι→ℝ, Function.Injective f ∧
      ∀ i, f i∈Ioo (r i-ε) (r i+ε) ∧ (P t).IsRoot (f i) ∧ f i≠0 := by
  obtain ⟨ε,hε,hs,hz,hd⟩ := finite_simple_brackets (P y) hp hn r hi hr h0
  exact ⟨ε,hε,preserve_brackets P y (fun i=>r i-ε) (fun i=>r i+ε)
    (fun i=>by linarith) hs (fun i=>hc _) (fun i=>hc _) hd hz⟩

end RKCert.ReviewedNative.SimpleRealRootPersistence
