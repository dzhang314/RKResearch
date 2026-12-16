module

public import RKCert.ReviewedNative.Chronological.RationalShiftFirstResidue
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

public section

/-! # The first subleading term of regular rational values at infinity -/

namespace RKResearch.Certified.Graded.Chronological

open scoped BigOperators

variable {K : Type*} [Field K]

/-- The coefficient of X⁻¹ of a regular rational function, without
completing the rational function field. -/
noncomputable def infinityFirstJet (f : RatFunc K) : K :=
  infinityResidue ((RatFunc.X : RatFunc K)*(f-RatFunc.C (infinityResidue f)))

/-- The first jet is the residue of the normalized difference from its constant term. -/
theorem infinityFirstJet_entry (f : RatFunc K) :
    infinityFirstJet f = infinityResidue ((RatFunc.X : RatFunc K) *
      (f - RatFunc.C (infinityResidue f))) := by
  rw [infinityFirstJet]

private theorem growthBelow_le {f : RatFunc K} {d : ℤ} (nonneg : 0≤d)
    (h : rationalGrowthBelow f d) : f.intDegree≤d := by
  rcases h with f0 | h
  · rwa [f0,RatFunc.intDegree_zero]
  · exact h.le

private theorem growthBelow_mono {f : RatFunc K} {d e : ℤ}
    (h : rationalGrowthBelow f d) (le : d≤e) : rationalGrowthBelow f e := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans_le le)

private theorem firstJet_scale_regular {f : RatFunc K} (hf : f.intDegree≤0) :
    ((RatFunc.X : RatFunc K)*(f-RatFunc.C (infinityResidue f))).intDegree≤0 := by
  rcases infinityResidue_spec f hf with z | h
  · rw [z,mul_zero,RatFunc.intDegree_zero]
  · by_cases z : f-RatFunc.C (infinityResidue f)=0
    · rw [z,mul_zero,RatFunc.intDegree_zero]
    · rw [RatFunc.intDegree_mul RatFunc.X_ne_zero z,RatFunc.intDegree_X]
      omega

private theorem regMul {f g : RatFunc K} (hf : f.intDegree≤0) (hg : g.intDegree≤0) :
    (f*g).intDegree≤0 := by
  simpa only [add_zero] using rational_intDegree_mul_le_of_nonneg
    (by decide : 0≤(0:ℤ)+0) hf hg

theorem infinityFirstJet_const (a : K) : infinityFirstJet (RatFunc.C a)=0 := by
  unfold infinityFirstJet
  rw [infinityResidue_const,sub_self,mul_zero]
  exact infinityResidue_eq_zero_of_below (Or.inl rfl)

theorem infinityFirstJet_add {f g : RatFunc K} (hf : f.intDegree≤0) (hg : g.intDegree≤0) :
    infinityFirstJet (f+g)=infinityFirstJet f+infinityFirstJet g := by
  unfold infinityFirstJet
  rw [infinityResidue_add hf hg,map_add]
  have e : (RatFunc.X : RatFunc K)*(f+g-(RatFunc.C (infinityResidue f)+RatFunc.C (infinityResidue g))) =
      RatFunc.X*(f-RatFunc.C (infinityResidue f))+RatFunc.X*(g-RatFunc.C (infinityResidue g)) := by ring
  rw [e,infinityResidue_add (firstJet_scale_regular hf) (firstJet_scale_regular hg)]

/-- The ordinary first-order product rule for the same regular residues. -/
theorem infinityFirstJet_mul {f g : RatFunc K} (hf : f.intDegree≤0) (hg : g.intDegree≤0) :
    infinityFirstJet (f*g)=infinityFirstJet f*infinityResidue g+infinityResidue f*infinityFirstJet g := by
  unfold infinityFirstJet
  rw [infinityResidue_mul hf hg,map_mul]
  have e : (RatFunc.X : RatFunc K)*(f*g-RatFunc.C (infinityResidue f)*RatFunc.C (infinityResidue g)) =
      (RatFunc.X*(f-RatFunc.C (infinityResidue f)))*g+
        RatFunc.C (infinityResidue f)*(RatFunc.X*(g-RatFunc.C (infinityResidue g))) := by ring
  have rc : (RatFunc.C (infinityResidue f)).intDegree≤0 := by rw [RatFunc.intDegree_C]
  have df := firstJet_scale_regular hf
  have dg := firstJet_scale_regular hg
  rw [e,infinityResidue_add (regMul df hg) (regMul rc dg),
    infinityResidue_mul df hg,infinityResidue_mul rc dg,infinityResidue_const]

theorem infinityFirstJet_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i∈s, (f i).intDegree≤0) :
    infinityFirstJet (∑ i∈s, f i)=∑ i∈s, infinityFirstJet (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      simpa only [map_zero] using infinityFirstJet_const (0:K)
  | insert i s ni ih =>
      have hi := hf i (Finset.mem_insert_self i s)
      have hs (j) (hj : j∈s) := hf j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert ni,Finset.sum_insert ni,
        infinityFirstJet_add hi (infinityResidue_sum s f hs).1,ih hs]

/-- At a regular value, the shift fixes both retained coefficients. -/
theorem infinityFirstJet_shift (a : K) {f : RatFunc K} (hf : f.intDegree≤0) :
    infinityFirstJet (parameterShift a f)=infinityFirstJet f := by
  let σ := parameterShift a
  let y := RatFunc.C (infinityResidue f)
  let X : RatFunc K := RatFunc.X
  have reg : (σ f).intDegree≤0 := by rwa [parameterShift_intDegree]
  have eq : σ (X*(f-y))-(X*(σ f-y)) = RatFunc.C a*σ (f-y) := by
    have sy : σ y=y := by
      dsimp only [y,σ]
      rw [← RatFunc.algebraMap_eq_C,AlgEquiv.commutes]
    rw [map_mul,map_sub,sy,show σ X=X+RatFunc.C a by
      rw [show σ X=parameterShift a RatFunc.X from rfl,parameterShift_X,RatFunc.algebraMap_eq_C]]
    ring
  have small : rationalGrowthBelow (RatFunc.C a*σ (f-y)) 0 := by
    rw [mul_comm]
    simpa only [add_zero] using ((infinityResidue_spec f hf).shift a).mul
      (RatFunc.intDegree_C (K := K) a).le
  have comp : infinityResidue (σ (X*(f-y)))=infinityResidue (X*(σ f-y)) := by
    apply infinityResidue_eq_of_below_sub
    · rw [parameterShift_intDegree]
      exact firstJet_scale_regular hf
    · have h := firstJet_scale_regular reg
      rwa [infinityResidue_shift a hf] at h
    · rwa [eq]
  unfold infinityFirstJet
  rw [infinityResidue_shift a hf]
  exact comp.symm.trans (infinityResidue_shift a (firstJet_scale_regular hf))

/-- A discrepancy two grades below regular contributes neither
the constant nor the first subleading coefficient. -/
theorem infinityFirstJet_eq_of_below_sub {f g : RatFunc K}
    (hf : f.intDegree≤0) (hg : g.intDegree≤0) (h : rationalGrowthBelow (f-g) (-1)) :
    infinityFirstJet f=infinityFirstJet g := by
  let X : RatFunc K := RatFunc.X
  have equal := infinityResidue_eq_of_below_sub hf hg (growthBelow_mono h (by decide : -1≤(0:ℤ)))
  unfold infinityFirstJet
  apply infinityResidue_eq_of_below_sub (firstJet_scale_regular hf) (firstJet_scale_regular hg)
  have eq : X*(f-RatFunc.C (infinityResidue f))-X*(g-RatFunc.C (infinityResidue g))=X*(f-g) := by
    rw [equal]
    ring
  change rationalGrowthBelow (X*(f-RatFunc.C (infinityResidue f))-X*(g-RatFunc.C (infinityResidue g))) 0
  rw [eq,mul_comm]
  simpa only [neg_add_cancel] using h.mul (RatFunc.intDegree_X (K := K)).le

/-- Normalizing a translated value of grade d adds exactly d·a
times its leading residue to its first jet. -/
theorem infinityFirstJet_normalized_shift (a : K) (d : ℤ) {f : RatFunc K}
    (hf : f.intDegree≤0) :
    let x : RatFunc K := RatFunc.X
    let r := parameterShift a x/x
    let S := r^d*parameterShift a f
    S.intDegree≤0 ∧ infinityResidue S=infinityResidue f ∧
      infinityFirstJet S=infinityFirstJet f+(d:K)*a*infinityResidue f := by
  intro x r S
  obtain ⟨rReg,rUnit,_,rJet⟩ := parameterShift_power_ratio_first_residue a d
  have sfReg : (parameterShift a f).intDegree≤0 := by rwa [parameterShift_intDegree]
  have reg : S.intDegree≤0 := regMul rReg sfReg
  have rs : infinityResidue S=infinityResidue f := by
    change infinityResidue (r^d*parameterShift a f)=_
    rw [infinityResidue_mul rReg sfReg,rUnit,one_mul,infinityResidue_shift a hf]
  have first : infinityFirstJet (r^d)=(d:K)*a := by
    unfold infinityFirstJet
    rwa [rUnit,map_one]
  refine ⟨reg,rs,?_⟩
  change infinityFirstJet (r^d*parameterShift a f)=_
  rw [infinityFirstJet_mul rReg sfReg,rUnit,one_mul,infinityFirstJet_shift a hf,
    infinityResidue_shift a hf,first,add_comm]

end RKResearch.Certified.Graded.Chronological
