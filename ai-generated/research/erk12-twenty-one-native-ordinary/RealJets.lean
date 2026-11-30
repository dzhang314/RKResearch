module

public import Concrete
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open scoped Matrix

set_option maxHeartbeats 500000
set_option maxRecDepth 15000
variable {v s : ℝ} (r : RootAt v s)

noncomputable def mon (x : ℝ) (p : Bool) (j : Nat) : ℝ :=
  if p then x^(j+1)/(j+1:ℕ) else x^j

noncomputable def jet (x : ℝ) (p : Bool) (n : Nat) (a : Nat→ℝ) : ℝ :=
  ∑ j ∈ Finset.range n,a j*mon x p j

noncomputable def nomCoeff (t : Tree) (j : Nat) : ℝ :=
  if j+1=t.size then nom t else 0

theorem decCoeffZero (t : Tree) (j : Nat) (hj : 5≤j) : decCoeff v s t j=0 := by
  unfold decCoeff
  have h : HeadReplay.decoder.length≤j := hj
  rw [List.getElem?_eq_none h]
  simp [HeadReplay.atC]

theorem decCoeffMat (t : Tree) (j : Fin 5) :
    (D *ᵥ (model r).front t) j=decCoeff v s t j.val := rfl

theorem nominalJet (t : Tree) (i : Fin 20) (n : Nat) (hn : t.size≤n) (p : Bool) :
    jet (C v s i) p n (nomCoeff t) =
      if p then (model r).pvec t i else (model r).nvec t i := by
  have hp := size_pos t
  have hs : t.size-1+1=t.size := by omega
  unfold jet
  rw [Finset.sum_eq_single_of_mem (t.size-1) (Finset.mem_range.mpr (by omega))]
  · cases p
    · simp only [nomCoeff,hs,ite_true,Bool.false_eq_true,ite_false,mon]
      rfl
    · simp only [nomCoeff,hs,ite_true,mon,Model.pvec,inv_factorial,model]
      ring
  · intro j hj hh
    have hzero : j+1≠t.size := by omega
    simp [nomCoeff,hzero]

theorem decoderJet (t : Tree) (i : Fin 20) (n : Nat) (hn : 5≤n) (p : Bool) :
    jet (C v s i) p n (decCoeff v s t) =
      if p then (model r).intD ((model r).front t) i
      else (model r).evalD ((model r).front t) i := by
  have hsum : jet (C v s i) p n (decCoeff v s t) =
        ∑ j : Fin 5, decCoeff v s t j.val*mon (C v s i) p j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j=>decCoeff v s t j*mon (C v s i) p j) 5,jet]
    symm
    apply Finset.sum_subset
    · exact Finset.range_mono hn
    · intro j hj hnot
      rw [Finset.mem_range] at hj
      have hge : 5≤j := by by_contra h; exact hnot (Finset.mem_range.mpr (by omega))
      rw [decCoeffZero t j hge,zero_mul]
  rw [hsum]
  cases p with
  | false =>
    change _ = ((E v s*D)*ᵥ (model r).front t) i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    change decCoeff v s t j.val*(C v s i)^j.val =
      (C v s i)^j.val * (D *ᵥ (model r).front t) j
    rw [decCoeffMat r t j,mul_comm]
  | true =>
    change _ = ((I v s*D)*ᵥ (model r).front t) i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_congr rfl
    intro j _
    change decCoeff v s t j.val*((C v s i)^(j.val+1)/(j.val+1:ℕ)) =
      ((C v s i)^(j.val+1)/(j.val+1:ℕ)) * (D *ᵥ (model r).front t) j
    rw [decCoeffMat r t j,mul_comm]

theorem rhoJet (t : Tree) (i : Fin 20) (n : Nat) (hn : 5≤n) (ht : t.size≤n) (p : Bool) :
    jet (C v s i) p n (rho v s t) =
      if p then (model r).pvec t i - (model r).intD ((model r).front t) i
      else (model r).nvec t i - (model r).evalD ((model r).front t) i := by
  have h := nominalJet r t i n ht p
  have hg := decoderJet r t i n hn p
  have hsub : jet (C v s i) p n (rho v s t) =
       jet (C v s i) p n (nomCoeff t) - jet (C v s i) p n (decCoeff v s t) := by
    simp only [jet,←Finset.sum_sub_distrib,rho,nomCoeff,sub_mul]
  rw [hsub,h,hg]
  cases p <;> rfl

theorem headDenNE (t : Tree) : (HeadReplay.den t:ℝ)≠0 := by
  have hf : (forestNat t:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (forest_pos t))
  simp only [HeadReplay.den,Int.cast_mul,RawFold.scale_real,real_nat_int]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) hf

theorem early_actual : (model r).Early := by
  have hρ : ∀ t : Tree, t.size≤5 → ∀ j<5,rho v s t j=0 := by
    intro t ht j hj
    have hz := source_real v s t j
    rw [HeadReplay.low t ht j (by omega),Int.cast_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (headDenNE t)
  have hjet : ∀ (t : Tree), t.size≤5 → ∀ (i : Fin 20) (p : Bool),
      jet (C v s i) p 5 (rho v s t)=0 := by
    intro t ht i p
    unfold jet
    apply Finset.sum_eq_zero
    intro j hj
    rw [hρ t ht j (Finset.mem_range.mp hj),zero_mul]
  constructor
  · intro t ht
    funext i
    have h := rhoJet r t i 5 (by decide) ht false
    rw [hjet t ht] at h
    exact (sub_eq_zero.mp h.symm).symm
  · intro t ht
    funext i
    have h := rhoJet r t i 5 (by decide) ht true
    rw [hjet t ht] at h
    exact (sub_eq_zero.mp h.symm).symm

end ERK12Native.Attach
#print axioms ERK12Native.Attach.early_actual
