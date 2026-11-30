module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # One original weighted-seed mask and three original ordinary reads -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K]

private theorem paid_mask_polynomial {d : Nat} (x b : Fin 8→K) (M : K[X] →ₗ[K] K)
    (paid : ∀ j : Nat,j<d→(∑ i:Fin 8,b i*(x i)^j)=M (X^j))
    (F : K[X]) (hF : F.degree<(d:WithBot Nat)) :
    (∑ i:Fin 8,b i*F.eval (x i))=M F := by
  by_cases hz : F=0
  · simp [hz]
  have nd := (natDegree_lt_iff_degree_lt hz).mpr hF
  let row : K[X] →ₗ[K] K := ∑ i:Fin 8, b i • leval (x i)
  have row_apply (P : K[X]) : row P=∑ i:Fin 8,b i*P.eval (x i) := by
    simp [row,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,leval]
  rw [←row_apply F,as_sum_range_C_mul_X_pow' F nd,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [C_mul',map_smul,map_smul,row_apply]
  simp only [eval_pow,eval_X]
  rw [paid _ (Finset.mem_range.mp hj)]

/-- Any two additional erased factors on the same four-root mask. -/
def maskCardinal (F : K[X]) (u v : K) : K[X] :=
  (X-C u)*(X-C v)*F

private theorem maskCardinal_deg (F : K[X]) (h : F.natDegree≤4) (u v : K) :
    (maskCardinal F u v).degree<(7:WithBot Nat) := by
  have nd : (maskCardinal F u v).natDegree≤6 :=
    natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_X_sub_C_le u) (natDegree_X_sub_C_le v)) h
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show (maskCardinal F u v).natDegree<7 by omega))

private theorem maskCardinal_eval (F : K[X]) (u v x : K) :
    (maskCardinal F u v).eval x=(x-u)*(x-v)*F.eval x := by
  simp only [maskCardinal,eval_mul,eval_sub,eval_X,eval_C]

private theorem sum_three_slots (f : Fin 8→K) (o h r : Fin 8)
    (oh : o≠h) (or' : o≠r) (hr : h≠r)
    (off : ∀ i, i≠o→i≠h→i≠r→f i=0) :
    (∑ i:Fin 8,f i)=f o+f h+f r := by
  let s : Finset (Fin 8) := {o,h,r}
  have sb : s⊆Finset.univ := Finset.subset_univ s
  have zero (i : Fin 8) (_ : i∈(Finset.univ:Finset (Fin 8))) (hn : i∉s) : f i=0 := by
    have hn' : ¬ (i=o ∨ i=h ∨ i=r) := by
      simpa only [s,Finset.mem_insert,Finset.mem_singleton] using hn
    exact off i
      (fun z=>hn' (Or.inl z))
      (fun z=>hn' (Or.inr (Or.inl z)))
      (fun z=>hn' (Or.inr (Or.inr z)))
  rw [←Finset.sum_subset sb zero]
  simp [s,Finset.sum_insert,oh,or',hr,add_assoc]

/-- A fraction-free affine seed read at a chosen true physical stage.
No label distinctness is assumed in this identity. The only three
positions kept by F must be literal distinct stages. Every other
stage, including any coincident pair, is required to be masked.

The ordinary three reads have degree at most six and the weighted
seed read has degree at most four. There is no assumed cardinal split,
no first/fourth advance, and no division. -/
theorem literal_three_slot_mask
    (M : K[X] →ₗ[K] K) (x b g : Fin 8→K) (F : K[X]) (hF : F.natDegree≤4)
    (o h r : Fin 8) (oh : o≠h) (or' : o≠r) (hr : h≠r)
    (mask : ∀ i, i≠o→i≠h→i≠r→F.eval (x i)=0)
    (mass : ∀ j:Nat,j<7→(∑ i:Fin 8,b i*(x i)^j)=M (X^j))
    (seed : ∀ j:Nat,j<5→(∑ i:Fin 8,(b i*g i)*(x i)^j)=0) :
    let W₀ := M (maskCardinal F (x h) (x r))
    let Wₕ := M (maskCardinal F (x o) (x r))
    let Wᵣ := M (maskCardinal F (x o) (x h))
    (x h-x r)*g o*W₀+(x r-x o)*g h*Wₕ=(x h-x o)*g r*Wᵣ := by
  have read (v w : K) :
      M (maskCardinal F v w)=
        b o*((x o-v)*(x o-w)*F.eval (x o))+
        b h*((x h-v)*(x h-w)*F.eval (x h))+
        b r*((x r-v)*(x r-w)*F.eval (x r)) := by
    have p := paid_mask_polynomial (d:=7) x b (M) mass
      (maskCardinal F v w) (maskCardinal_deg F hF v w)
    have sup (i : Fin 8) (ho : i≠o) (hh : i≠h) (hr' : i≠r) :
        b i*(maskCardinal F v w).eval (x i)=0 := by
      simp only [maskCardinal_eval,mask i ho hh hr',mul_zero]
    rw [sum_three_slots _ o h r oh or' hr sup] at p
    simpa only [maskCardinal_eval] using p.symm
  have read₀ : M (maskCardinal F (x h) (x r))=
      b o*((x o-x h)*(x o-x r)*F.eval (x o)) := by
    simpa only [sub_self,zero_mul,mul_zero,add_zero] using read (x h) (x r)
  have readₕ : M (maskCardinal F (x o) (x r))=
      b h*((x h-x o)*(x h-x r)*F.eval (x h)) := by
    simpa only [sub_self,zero_mul,mul_zero,zero_add,add_zero] using read (x o) (x r)
  have readᵣ : M (maskCardinal F (x o) (x h))=
      b r*((x r-x o)*(x r-x h)*F.eval (x r)) := by
    simpa only [sub_self,zero_mul,mul_zero,zero_add] using read (x o) (x h)
  have d : F.degree<(5:WithBot Nat) :=
    lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show F.natDegree<5 by omega))
  have zero := paid_mask_polynomial (d:=5) x (fun i=>b i*g i)
    0 (by simpa only [LinearMap.zero_apply] using seed) F d
  have sup (i : Fin 8) (ho : i≠o) (hh : i≠h) (hr' : i≠r) :
      (b i*g i)*F.eval (x i)=0 := by rw [mask i ho hh hr',mul_zero]
  rw [sum_three_slots _ o h r oh or' hr sup] at zero
  simp only [LinearMap.zero_apply] at zero
  dsimp only
  rw [read₀,readₕ,readᵣ]
  linear_combination -((x h-x o)*(x r-x o)*(x r-x h))*zero

/-- Two singleton arithmetic rear reads with the same actual scale
need not be divided by that scale. -/
theorem literal_pair_of_mask_reads {U₀ U₁ V₀ V₁ σ : K}
    (e₀ : U₀=σ*V₀) (e₁ : U₁=σ*V₁) :
    U₀*V₁-U₁*V₀=0 := by rw [e₀,e₁]; ring

#print axioms literal_three_slot_mask
#print axioms literal_pair_of_mask_reads

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
