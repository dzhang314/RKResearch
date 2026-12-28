module
public import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
@[expose] public section
namespace RKResearch.Certified.Graded.SquareCircuit

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
open Classical

/-- Distinct roots through a specified right endpoint. -/
def rootsThrough (P : ℝ[X]) (a : ℝ) : Finset ℝ := P.roots.toFinset.filter (·≤a)

/-- The corresponding number of roots counted with multiplicity. -/
def rootCountThrough (P : ℝ[X]) (a : ℝ) : ℕ :=
  ∑ x∈rootsThrough P a,P.rootMultiplicity x

theorem rootsThrough_positive {P : ℝ[X]} {a x : ℝ} (h : x∈rootsThrough P a) :
    0<P.rootMultiplicity x := by
  rw [←count_roots,Multiset.count_pos]
  exact Multiset.mem_toFinset.mp (Finset.mem_filter.mp h).1

theorem rootCountThrough_le_degree (P : ℝ[X]) (a : ℝ) :
    rootCountThrough P a≤P.natDegree := by
  unfold rootCountThrough
  calc
    _ ≤ ∑ x∈P.roots.toFinset,P.rootMultiplicity x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)
    _ = P.roots.card := by simp only [←count_roots,Multiset.toFinset_sum_count_eq]
    _ ≤ _ := card_roots' P

/-- Local Rolle bound on the multiplicity count in the half-line. -/
theorem rootCountThrough_derivative (P : ℝ[X]) (a : ℝ) (hn : P.derivative≠0) :
    rootCountThrough P a≤rootCountThrough P.derivative a+1 := by
  have hp : P≠0 := ne_of_apply_ne derivative (by rwa [derivative_zero])
  let S := rootsThrough P a
  let T := rootsThrough P.derivative a
  have hc : S.card≤(T\S).card+1 := by
    apply Finset.card_le_sdiff_of_interleaved
    intro x hx y hy hxy _
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hx0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hx'.1)
    have hy0 := (mem_roots hp).mp (Multiset.mem_toFinset.mp hy'.1)
    obtain ⟨z,hz,hderiv⟩ := exists_deriv_eq_zero hxy P.continuousOn (hx0.trans hy0.symm)
    refine ⟨z,Finset.mem_filter.mpr ⟨?_,hz.2.le.trans hy'.2⟩,hz⟩
    rwa [Multiset.mem_toFinset,mem_roots hn,IsRoot,←P.deriv]
  change (∑ x∈S,P.rootMultiplicity x)≤(∑ x∈T,P.derivative.rootMultiplicity x)+1
  calc
    _ = (∑ x∈S,(P.rootMultiplicity x-1))+S.card := by
      rw [Finset.card_eq_sum_ones,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      exact (tsub_add_cancel_of_le (rootsThrough_positive hx)).symm
    _ ≤ (∑ x∈S,P.derivative.rootMultiplicity x)+((T\S).card+1) :=
      add_le_add (Finset.sum_le_sum fun _ _=>rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _) hc
    _ ≤ (∑ x∈S,P.derivative.rootMultiplicity x)+((∑ x∈T\S,P.derivative.rootMultiplicity x)+1) := by
      gcongr
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx=>rootsThrough_positive (Finset.mem_sdiff.mp hx).1
    _ = (∑ x∈S∪T,P.derivative.rootMultiplicity x)+1 := by
      rw [←add_assoc,←Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_self_eq_union]
    _ = _ := by
      congr 1
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x hx hxt
      have hxs := (Finset.mem_union.mp hx).resolve_right hxt
      have hxa := (Finset.mem_filter.mp hxs).2
      rw [←count_roots,Multiset.count_eq_zero]
      intro hmem
      exact hxt (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem,hxa⟩)

theorem rootCountThrough_add_site (P : ℝ[X]) {a b : ℝ} (hab : a<b)
    (hroot : 0<P.rootMultiplicity b) :
    rootCountThrough P a+P.rootMultiplicity b≤rootCountThrough P b := by
  have hb : b∈rootsThrough P b := by
    apply Finset.mem_filter.mpr
    refine ⟨Multiset.mem_toFinset.mpr ?_,le_rfl⟩
    rw [←Multiset.count_pos,count_roots]
    exact hroot
  have hn : b∉rootsThrough P a := fun h=> (not_le_of_gt hab) (Finset.mem_filter.mp h).2
  have hs : insert b (rootsThrough P a)⊆rootsThrough P b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hb
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.trans hab.le⟩
  unfold rootCountThrough
  calc
    _ = ∑ x∈insert b (rootsThrough P a),P.rootMultiplicity x := by
      rw [Finset.sum_insert hn,add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (by simp)

/-- Nested derivative interpolation at increasing sites is injective at the
full triangular dimension. The proof counts roots on an increasing half-line. -/
theorem birkhoff_polynomial_zero (d : ℕ) (hd : 0<d) (x : ℕ→ℝ)
    (mono : StrictMono x) (P : ℝ[X]) (degree : P.natDegree<d*(d+1)/2)
    (zero : ∀ i j, i≤j → j<d → ((derivative^[j]) P).eval (x i)=0) :
    P=0 := by
  by_contra hn
  have mult (r : ℕ) (hr : r<d) (hnr : (derivative^[r]) P≠0) :
      d-r≤((derivative^[r]) P).rootMultiplicity (x r) := by
    have h := lt_rootMultiplicity_of_isRoot_iterate_derivative
      (n:=d-r-1) hnr (t:=x r) (by
        intro m hm
        change ((derivative^[m]) ((derivative^[r]) P)).eval (x r)=0
        rw [←Function.iterate_add_apply]
        exact zero r (m+r) (by omega) (by omega))
    omega
  have hfirst : d≤P.rootMultiplicity (x 0) := by simpa using mult 0 hd hn
  have hfirst_mem : x 0∈rootsThrough P (x 0) := by
    apply Finset.mem_filter.mpr
    refine ⟨Multiset.mem_toFinset.mpr ?_,le_rfl⟩
    rw [←Multiset.count_pos,count_roots]
    omega
  have hfirst_count : d≤rootCountThrough P (x 0) := by
    unfold rootCountThrough
    exact hfirst.trans (Finset.single_le_sum (f:=fun y=>P.rootMultiplicity y) (fun _ _=>Nat.zero_le _) hfirst_mem)
  have hdP := hfirst_count.trans (rootCountThrough_le_degree P (x 0))
  have hdeg (r : ℕ) : ((derivative^[r]) P).natDegree=P.natDegree-r := by
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply',natDegree_derivative,ih]; omega
  have hnon (r : ℕ) (hr : r<d) : (derivative^[r]) P≠0 := by
    intro h
    have h' := hdeg r
    rw [h,natDegree_zero] at h'
    omega
  have hcount (r : ℕ) (hr : r<d) :
      (∑ k ∈ Finset.range (r+1), (d - k))≤rootCountThrough ((derivative^[r]) P) (x r)+r := by
    induction r with
    | zero => simpa using hfirst_count
    | succ r ih =>
        have hprev := ih (by omega)
        have hder : derivative ((derivative^[r]) P)=(derivative^[r+1]) P :=
          (Function.iterate_succ_apply' derivative r P).symm
        have hrol := rootCountThrough_derivative ((derivative^[r]) P) (x r)
          (by rw [hder]; exact hnon (r+1) hr)
        rw [hder] at hrol
        have hm := mult (r+1) hr (hnon (r+1) hr)
        have hadd := rootCountThrough_add_site ((derivative^[r+1]) P)
          (mono (Nat.lt_succ_self r)) (show 0<((derivative^[r+1]) P).rootMultiplicity (x (r+1)) by omega)
        rw [Finset.sum_range_succ]
        simp only [Nat.succ_eq_add_one] at *
        omega
  have hlast := hcount (d-1) (by omega)
  rw [show d-1+1=d by omega] at hlast
  have hsum : (∑ k ∈ Finset.range d, (d - k))=d*(d+1)/2 := by
    rw [←Finset.sum_range_reflect (fun k=>d-k) d]
    calc
      _ = ∑ k ∈ Finset.range d, (k+1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        omega
      _ = d*(d+1)/2 := by
        rw [Finset.sum_add_distrib,Finset.sum_range_id]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
        have hmul : d*(d+1)=d*(d-1)+2*d := by
          rw [show d+1=d-1+2 by omega,Nat.mul_add]
          ring
        rw [hmul]
        change d*(d-1)/2+d=(d*(d-1)+2*d)/2
        omega
  rw [hsum] at hlast
  have hlast_deg := rootCountThrough_le_degree ((derivative^[d-1]) P) (x (d-1))
  rw [hdeg] at hlast_deg
  omega

/-- In particular the rational sites 0,1,…,d−1 give an injective
nested derivative interpolation at the triangular dimension. -/
theorem rational_birkhoff_polynomial_zero (d : ℕ) (hd : 0<d)
    (P : ℚ[X]) (degree : P.natDegree<d*(d+1)/2)
    (zero : ∀ i j : ℕ, i≤j → j<d → ((derivative^[j]) P).eval (i:ℚ)=0) :
    P=0 := by
  let f : ℚ→+*ℝ := Rat.castHom ℝ
  apply Polynomial.map_injective f f.injective
  rw [Polynomial.map_zero]
  apply birkhoff_polynomial_zero d hd (fun i=>(i:ℝ)) (fun i j h=>by change (i:ℝ)<(j:ℝ); exact_mod_cast h)
  · rwa [natDegree_map_eq_of_injective f.injective]
  · intro i j hij hj
    rw [iterate_derivative_map P f j]
    have h : (i:ℝ)=f (i:ℚ) := by simp [f]
    rw [h,eval_map_apply,zero i j hij hj,map_zero]

end
end RKResearch.Certified.Graded.SquareCircuit
