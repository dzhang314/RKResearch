module
public import RKCert.ReviewedNative.OrderThreePrefixRing
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section
namespace RKResearch.Certified.SquareZeroUniversalWidth
open RKResearch.Certified.OrderThreePrefixRing PrefixRowModule TrivSqZeroExt
open scoped Matrix Classical BigOperators
noncomputable section

abbrev K := ZMod 2
abbrev V (r : ℕ) := Fin r → K
abbrev R (r : ℕ) := TrivSqZeroExt K (V r)
abbrev Target (r : ℕ) := (Fin 3 → K) × V r

variable {r : ℕ}

theorem defect_fst_zero (a : R r) (ha : a ∈ defectIdeal (R r)) : a.fst=0 := by
  have h : defectIdeal (R r) ≤ RingHom.ker (fstHom K K (V r)).toRingHom := by
    rw [defectIdeal,Ideal.span_le]
    rintro _ ⟨x,rfl⟩
    change (x^2-x).fst=0
    rw [fst_sub,pow_two,fst_mul]
    generalize x.fst = b
    fin_cases b <;> decide
  exact h ha

theorem inr_mem_defect (v : V r) : (inr v : R r) ∈ defectIdeal (R r) := by
  apply Ideal.subset_span
  refine ⟨-(inr v : R r),?_⟩
  simp [pow_two,TrivSqZeroExt.inr_mul_inr]

/-- Quotient read keeps the three scalar coordinates of the free
part and the radical part of the Boolean defect. -/
def targetRead (f : Prefix (R r) 3) : Target r :=
  (![ (read3 f 0).fst,(read3 f 1).fst,(read3 f 3).fst],(delta f).snd)

def targetReadAdd : Prefix (R r) 3 →+ Target r where
  toFun := targetRead
  map_zero' := by
    have h : read3 (0 : Prefix (R r) 3)=0 := read3Linear.map_zero
    have h' : delta (0 : Prefix (R r) 3)=0 := deltaLinear.map_zero
    simp [targetRead,h,h']
  map_add' f g := by
    have h : read3 (f+g)=read3 f+read3 g := read3Linear.map_add f g
    have h' : delta (f+g)=delta f+delta g := deltaLinear.map_add f g
    rw [show targetRead (f+g)=(_,_) from rfl]
    change (![ (read3 (f+g) 0).fst,(read3 (f+g) 1).fst,(read3 (f+g) 3).fst],(delta (f+g)).snd)=_
    rw [h,h']
    apply Prod.ext
    · funext i; fin_cases i <;> simp [targetRead]
    · simp [targetRead]

theorem targetRead_smul (a : R r) (f : Prefix (R r) 3) (hf : f ∈ feasible (R r) 3) :
    targetRead (a • f)=a.fst • targetRead f := by
  have h : read3 (a • f)=a • read3 f := read3Linear.map_smul a f
  have h' : delta (a • f)=a • delta f := deltaLinear.map_smul a f
  have hz := defect_fst_zero (delta f) (feasible_delta_mem f hf)
  unfold targetRead
  rw [h,h']
  apply Prod.ext
  · funext i; fin_cases i <;> simp [smul_eq_mul]
  · change (a*delta f).snd=a.fst • (delta f).snd
    simp [TrivSqZeroExt.snd_mul,hz,op_smul_eq_smul]

theorem targetRead_feasible_surjective (v : Target r) :
    ∃ f : Prefix (R r) 3,f ∈ feasible (R r) 3 ∧ targetRead f=v := by
  let a : R r := inl (v.1 0)
  let b : R r := inl (v.1 1)
  let c : R r := inl (v.1 2)
  let d : R r := inr v.2
  let f := a • e0+b • e1+c • e3+d • (eB : Prefix (R r) 3)
  have hf : f ∈ feasible (R r) 3 :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ mem_e0) (Submodule.smul_mem _ _ mem_e1))
      (Submodule.smul_mem _ _ mem_e3)) (ideal_basis_mem d (inr_mem_defect _))
  refine ⟨f,hf,?_⟩
  have hr : read3 f = a • read3 e0+b • read3 e1+c • read3 e3+d • read3 eB := by
    change read3Linear f = _
    simp only [f,map_add,map_smul]
    rfl
  have hdelta : delta f=d := by
    unfold delta
    rw [hr,read_e0,read_e1,read_e3,read_eB]
    simp [smul_eq_mul]
  unfold targetRead
  rw [hr,hdelta,read_e0,read_e1,read_e3,read_eB]
  apply Prod.ext
  · funext i; fin_cases i <;> simp [a,b,c,d,smul_eq_mul]
  · simp [d]

/-- The radical contributes one independent residue-module coordinate
per dimension, even though all these defects disappear upon ordinary
coefficientwise reduction. -/
theorem universal_width_lower (s : ℕ) (A : Matrix (Fin s) (Fin s) (R r))
    (h : (outputMap A 3).range = feasible (R r) 3) : r+3 ≤ s := by
  let L : (Fin s → K) →ₗ[K] Target r :=
    Fintype.linearCombination K (fun i => targetRead (stagePrefix A i 3))
  have hs : Function.Surjective L := by
    intro v
    obtain ⟨f,hf,hread⟩ := targetRead_feasible_surjective v
    obtain ⟨b,hb⟩ : f ∈ (outputMap A 3).range := h ▸ hf
    refine ⟨fun i => (b i).fst,?_⟩
    change (∑ i,(b i).fst • targetRead (stagePrefix A i 3)) = v
    calc
      _ = ∑ i,targetRead (b i • stagePrefix A i 3) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (targetRead_smul _ _ (stagePrefix_mem A i 3)).symm
      _ = targetRead (outputPrefix A b 3) := by
        change (∑ i,targetReadAdd (b i • stagePrefix A i 3)) = targetReadAdd _
        rw [←map_sum,outputPrefix_sum]
      _ = v := by rw [show outputPrefix A b 3=f from hb,hread]
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  change Module.finrank K ((Fin 3 → K) × (Fin r → K)) ≤ Module.finrank K (Fin s → K) at hd
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hd
  omega

def radicalBasis (r : ℕ) (i : Fin r) : R r := inr (Pi.single i 1)

theorem radical_generates_defect (r : ℕ) :
    Submodule.span (R r) (Set.range (fun i => (radicalBasis r i)^2-radicalBasis r i)) =
      (defectIdeal (R r) : Submodule (R r) (R r)) := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨_,rfl⟩
  · intro a ha
    have hf := defect_fst_zero a ha
    let b (i : Fin r) : R r := inl (-(a.snd i))
    apply (Submodule.mem_span_range_iff_exists_fun _).mpr
    refine ⟨b,?_⟩
    change (∑ i,b i * ((radicalBasis r i)^2-radicalBasis r i)) = a
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_sum,hf]
      simp [b,radicalBasis,pow_two]
    · rw [TrivSqZeroExt.snd_sum]
      simp only [b,radicalBasis,pow_two,TrivSqZeroExt.inr_mul_inr,zero_sub,mul_neg,
        TrivSqZeroExt.inl_mul_inr,TrivSqZeroExt.snd_neg,TrivSqZeroExt.snd_inr,neg_smul,neg_neg]
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]

theorem universal_width_upper (r : ℕ) :
    ∃ A : Matrix (Fin (r+3)) (Fin (r+3)) (R r),
      (∀ i j,i≤j → A i j=0) ∧ (outputMap A 3).range=feasible (R r) 3 := by
  rw [Nat.add_comm]
  exact exists_defect_chart (radicalBasis r) (radical_generates_defect r)


end
end RKResearch.Certified.SquareZeroUniversalWidth
