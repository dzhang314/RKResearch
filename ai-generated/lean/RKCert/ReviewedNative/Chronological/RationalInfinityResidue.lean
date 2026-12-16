module

public import RKCert.ReviewedNative.Chronological.RationalShiftDifference
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public section

/-! # Constant terms at infinity without a completion

The regular rational functions have a unique constant term modulo
strictly negative growth. The canonical monic denominator gives
that term by one polynomial coefficient. -/

namespace RKResearch.Certified.Graded.Chronological

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Strict degree bounds include zero at every grade. -/
@[expose] def rationalGrowthBelow (f : RatFunc K) (d : ℤ) : Prop :=
  f = 0 ∨ f.intDegree < d

theorem rationalGrowthBelow.add {f g : RatFunc K} {d : ℤ}
    (hf : rationalGrowthBelow f d) (hg : rationalGrowthBelow g d) :
    rationalGrowthBelow (f+g) d := by
  rcases hf with f0 | hf
  · simpa only [f0,zero_add] using hg
  rcases hg with g0 | hg
  · exact Or.inr (by rw [g0,add_zero]; exact hf)
  by_cases g0 : g=0
  · exact Or.inr (by rw [g0,add_zero]; exact hf)
  by_cases sum0 : f+g=0
  · exact Or.inl sum0
  have le : (f+g).intDegree ≤ max f.intDegree g.intDegree := by
    solve_by_elim only [RatFunc.intDegree_add_le,g0,sum0]
  exact Or.inr (le.trans_lt (max_lt hf hg))

theorem rationalGrowthBelow.neg {f : RatFunc K} {d : ℤ} (hf : rationalGrowthBelow f d) :
    rationalGrowthBelow (-f) d := by
  rcases hf with h | h
  · exact Or.inl (by rw [h,neg_zero])
  · exact Or.inr (by rwa [RatFunc.intDegree_neg])

theorem rationalGrowthBelow.sub {f g : RatFunc K} {d : ℤ}
    (hf : rationalGrowthBelow f d) (hg : rationalGrowthBelow g d) :
    rationalGrowthBelow (f-g) d := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem rationalGrowthBelow.mul {f g : RatFunc K} {a b : ℤ}
    (hf : rationalGrowthBelow f a) (hg : g.intDegree ≤ b) :
    rationalGrowthBelow (f*g) (a+b) := by
  rcases hf with f0 | hf
  · exact Or.inl (by rw [f0,zero_mul])
  by_cases f0 : f=0
  · exact Or.inl (by rw [f0,zero_mul])
  by_cases g0 : g=0
  · exact Or.inl (by rw [g0,mul_zero])
  exact Or.inr (by rw [RatFunc.intDegree_mul f0 g0]; exact add_lt_add_of_lt_of_le hf hg)

theorem rationalGrowthBelow.shift {f : RatFunc K} {d : ℤ} (a : K)
    (hf : rationalGrowthBelow f d) : rationalGrowthBelow (parameterShift a f) d := by
  rcases hf with h | h
  · exact Or.inl (by rw [h,map_zero])
  · exact Or.inr (by rwa [parameterShift_intDegree])

theorem rational_intDegree_add_le_of_nonneg {f g : RatFunc K} {d : ℤ}
    (d0 : 0 ≤ d) (hf : f.intDegree ≤ d) (hg : g.intDegree ≤ d) :
    (f+g).intDegree ≤ d := by
  by_cases g0 : g=0
  · simpa only [g0,add_zero] using hf
  by_cases sum0 : f+g=0
  · simpa only [sum0,RatFunc.intDegree_zero] using d0
  have le : (f+g).intDegree ≤ max f.intDegree g.intDegree := by
    solve_by_elim only [RatFunc.intDegree_add_le,g0,sum0]
  exact le.trans (max_le hf hg)

theorem rational_intDegree_mul_le_of_nonneg {f g : RatFunc K} {d e : ℤ}
    (nn : 0 ≤ d+e) (hf : f.intDegree ≤ d) (hg : g.intDegree ≤ e) :
    (f*g).intDegree ≤ d+e := by
  by_cases f0 : f=0
  · simpa only [f0,zero_mul,RatFunc.intDegree_zero] using nn
  by_cases g0 : g=0
  · simpa only [g0,mul_zero,RatFunc.intDegree_zero] using nn
  rw [RatFunc.intDegree_mul f0 g0]
  exact add_le_add hf hg

/-- The degree-zero coefficient of a regular rational function at
infinity. The denominator in this representation is monic. -/
noncomputable def infinityResidue (f : RatFunc K) : K := f.num.coeff f.denom.natDegree

theorem infinityResidue_spec (f : RatFunc K) (hf : f.intDegree ≤ 0) :
    rationalGrowthBelow (f-RatFunc.C (infinityResidue f)) 0 := by
  let p := f.num
  let q := f.denom
  let a := infinityResidue f
  let n := p-C a*q
  let τ := algebraMap K[X] (RatFunc K)
  have hd : p.natDegree ≤ q.natDegree := by
    change (p.natDegree : ℤ)-q.natDegree ≤ 0 at hf
    omega
  have q0 : q ≠ 0 := f.denom_ne_zero
  have raw : n.natDegree ≤ q.natDegree :=
    (natDegree_sub_le p (C a*q)).trans (max_le hd (natDegree_C_mul_le _ _))
  have coeff : n.coeff q.natDegree = 0 := by
    change (p-C a*q).coeff q.natDegree = 0
    rw [coeff_sub,coeff_C_mul,coeff_natDegree,f.monic_denom.leadingCoeff,mul_one]
    exact sub_self a
  have fraction : f-RatFunc.C a = τ n/τ q := by
    calc
      _ = τ p/τ q-RatFunc.C a := congrArg (fun w => w-RatFunc.C a) (RatFunc.num_div_denom f).symm
      _ = (τ p-τ (C a*q))/τ q := by
        rw [map_mul,RatFunc.algebraMap_C,sub_div,mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero q0)]
      _ = τ n/τ q := by rw [show n=p-C a*q from rfl,map_sub]
  change rationalGrowthBelow (f-RatFunc.C a) 0
  rw [fraction]
  by_cases n0 : n=0
  · exact Or.inl (by rw [n0,map_zero,zero_div])
  have lt : n.natDegree < q.natDegree := by
    apply lt_of_le_of_ne raw
    intro eq
    exact (leadingCoeff_ne_zero.mpr n0) (by rw [← coeff_natDegree,eq,coeff])
  exact Or.inr (by
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero n0) (RatFunc.algebraMap_ne_zero q0),
      RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
    omega)

private theorem infinityResidue_unique (f : RatFunc K) (hf : f.intDegree ≤ 0)
    (a : K) (ha : rationalGrowthBelow (f-RatFunc.C a) 0) :
    infinityResidue f = a := by
  have small := ha.sub (infinityResidue_spec f hf)
  have eq : (f-RatFunc.C a)-(f-RatFunc.C (infinityResidue f)) =
      RatFunc.C (infinityResidue f-a) := by rw [map_sub]; abel
  rw [eq] at small
  rcases small with z | z
  · apply sub_eq_zero.mp
    apply (RatFunc.C_injective (K := K))
    simpa only [map_zero] using z
  · rw [RatFunc.intDegree_C] at z
    omega

theorem infinityResidue_eq_zero_of_below {f : RatFunc K} (h : rationalGrowthBelow f 0) :
    infinityResidue f = 0 := by
  have le : f.intDegree ≤ 0 := by
    rcases h with h | h
    · simp [h]
    · exact h.le
  apply infinityResidue_unique f le
  simpa only [map_zero,sub_zero] using h

theorem infinityResidue_ne_zero_of_degree_zero {f : RatFunc K} (f0 : f ≠ 0)
    (deg : f.intDegree = 0) : infinityResidue f ≠ 0 := by
  intro z
  have h := infinityResidue_spec f deg.le
  rw [z,map_zero,sub_zero] at h
  exact (h.resolve_left f0).ne deg

theorem infinityResidue_const (a : K) : infinityResidue (RatFunc.C a) = a := by
  apply infinityResidue_unique _ (by rw [RatFunc.intDegree_C])
  exact Or.inl (sub_self _)

theorem infinityResidue_add {f g : RatFunc K} (hf : f.intDegree ≤ 0) (hg : g.intDegree ≤ 0) :
    infinityResidue (f+g) = infinityResidue f + infinityResidue g := by
  apply infinityResidue_unique _ (rational_intDegree_add_le_of_nonneg le_rfl hf hg)
  rw [map_add]
  have eq : (f+g)-(RatFunc.C (infinityResidue f)+RatFunc.C (infinityResidue g)) =
    (f-RatFunc.C (infinityResidue f))+(g-RatFunc.C (infinityResidue g)) := by abel
  rw [eq]
  exact (infinityResidue_spec f hf).add (infinityResidue_spec g hg)

theorem infinityResidue_mul {f g : RatFunc K} (hf : f.intDegree ≤ 0) (hg : g.intDegree ≤ 0) :
    infinityResidue (f*g) = infinityResidue f * infinityResidue g := by
  have reg : (f*g).intDegree ≤ 0 := by
    simpa only [add_zero] using rational_intDegree_mul_le_of_nonneg (by decide : 0 ≤ (0:ℤ)+0) hf hg
  apply infinityResidue_unique _ reg
  let a := RatFunc.C (infinityResidue f)
  let b := RatFunc.C (infinityResidue g)
  rw [map_mul]
  change rationalGrowthBelow (f*g-a*b) 0
  have step : f*g-a*b=(f-a)*g+(g-b)*a := by
    rw [sub_mul,sub_mul,mul_comm g a,mul_comm b a]
    abel
  rw [step]
  have l := (infinityResidue_spec f hf).mul hg
  have r := (infinityResidue_spec g hg).mul (show a.intDegree ≤ 0 from (RatFunc.intDegree_C _).le)
  simpa only [add_zero] using l.add r

theorem infinityResidue_shift (x : K) {f : RatFunc K} (hf : f.intDegree ≤ 0) :
    infinityResidue (parameterShift x f) = infinityResidue f := by
  apply infinityResidue_unique _ (by rwa [parameterShift_intDegree])
  have eq : parameterShift x (f-RatFunc.C (infinityResidue f)) =
      parameterShift x f-RatFunc.C (infinityResidue f) := by
    rw [map_sub,RatFunc.algebraMap_eq_C.symm,AlgEquiv.commutes]
  rw [← eq]
  exact (infinityResidue_spec f hf).shift x

/-- Equal regular values modulo negative degree have equal residues. -/
theorem infinityResidue_eq_of_below_sub {f g : RatFunc K}
    (hf : f.intDegree ≤ 0) (hg : g.intDegree ≤ 0) (h : rationalGrowthBelow (f-g) 0) :
    infinityResidue f = infinityResidue g := by
  apply infinityResidue_unique _ hf
  have e : f-RatFunc.C (infinityResidue g) = (f-g)+(g-RatFunc.C (infinityResidue g)) := by abel
  rw [e]
  exact h.add (infinityResidue_spec g hg)

theorem infinityResidue_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (reg : ∀ i ∈ s, (f i).intDegree ≤ 0) :
    (∑ i ∈ s, f i).intDegree ≤ 0 ∧
    infinityResidue (∑ i ∈ s, f i) = ∑ i ∈ s, infinityResidue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [infinityResidue_eq_zero_of_below (Or.inl rfl : rationalGrowthBelow (0 : RatFunc K) 0)]
  | insert i s hi ih =>
    have ri := reg i (Finset.mem_insert_self i s)
    obtain ⟨r,e⟩ := ih (fun j hj => reg j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨rational_intDegree_add_le_of_nonneg le_rfl ri r, by rw [infinityResidue_add ri r,e]⟩

end RKResearch.Certified.Graded.Chronological
