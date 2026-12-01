module
public import ERK12WidthEighteenMinimumEntireRawLivePrimitives
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

/-- A nonzero living clock after a wholly raw grade-six pure bank
cannot have only two nonzero predecessor clock values. Integrating
the predecessor polynomial X(X-a)(X-z), and its first two
clock multiples, uses just the original first six row moments. -/
theorem entirely_raw_nonzero_living_two_predecessor_values_false
    (strict : ∀ j k,j≤k → A j k=0) (raw : zeroSpace A 6≤ghostSpace b)
    {i : Fin 18} (live : b i≠0) (nonzero : nodes A i≠0)
    (a z : K) (prefixValues : ∀ j < i,nodes A j=0 ∨ nodes A j=a ∨ nodes A j=z) : False := by
  let c := nodes A
  let x := c i
  let C (n : ℕ) : Fin 18→K := fun j=>(c j)^n
  let w (n : ℕ) : K := mat A (C n) i
  have recurrence (n : ℕ) : w (n+3)-(a+z)*w (n+2)+(a*z)*w (n+1)=0 := by
    let v := C (n+3)-(a+z) • C (n+2)+(a*z) • C (n+1)
    have before (j : Fin 18) (hj : j < i) : v j=0 := by
      have factor : v j=(c j)^(n+1)*((c j-a)*(c j-z)) := by
        simp only [v,C,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
        rw [show n+3=(n+1)+2 by omega, show n+2=(n+1)+1 by omega]
        simp only [pow_add,pow_one]
        ring
      rw [factor]
      rcases prefixValues j hj with zero|left|right
      · change c j=0 at zero
        rw [zero,zero_pow (Nat.succ_ne_zero n),zero_mul]
      · change c j=a at left
        rw [left,sub_self,zero_mul,mul_zero]
      · change c j=z at right
        rw [right,sub_self,mul_zero,mul_zero]
    have h := causal_mat strict i v before
    simpa only [v,w,map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using h
  have tap (n : ℕ) (pn : n≤5) : w n=x^(n+1)/((n+1:ℕ):K) := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).mpr
    rw [mul_comm]
    exact entirely_raw_living_monomial_exact raw live pn
  have q : x^4/4-(a+z)*(x^3/3)+(a*z)*(x^2/2)=0 := by
    have e := recurrence 0
    norm_num only [Nat.reduceAdd] at e
    rw [tap 3 (by decide),tap 2 (by decide),tap 1 (by decide)] at e
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using e
  have f : x^5/5-(a+z)*(x^4/4)+(a*z)*(x^3/3)=0 := by
    have e := recurrence 1
    norm_num only [Nat.reduceAdd] at e
    rw [tap 4 (by decide),tap 3 (by decide),tap 2 (by decide)] at e
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using e
  have s : x^6/6-(a+z)*(x^5/5)+(a*z)*(x^4/4)=0 := by
    have e := recurrence 2
    norm_num only [Nat.reduceAdd] at e
    rw [tap 5 (by decide),tap 4 (by decide),tap 3 (by decide)] at e
    simpa only [Nat.reduceAdd,Nat.cast_ofNat] using e
  have impossible : x^6=0 := by
    linear_combination (180*x^2)*q-(720*x)*f+600*s
  exact (pow_ne_zero 6 nonzero) impossible

omit [CharZero K] in
/-- Actual distinct nonzero clock values of original zero-weight
donors strictly before a physical index. -/
def originalRawNonzeroDonorClocks (A : Matrix (Fin 18) (Fin 18) K)
    (b : Fin 18→K) (i : Fin 18) : Finset K := by
  classical
  exact (Finset.univ.filter (fun j=>j < i ∧ b j=0 ∧ nodes A j≠0)).image (nodes A)

/-- The first nonzero living physical row follows at least three
different nonzero raw abscissae. No positivity or numerical order
of those abscissae has been assumed. -/
theorem entirely_raw_first_nonzero_living_has_three_ghost_clocks
    (strict : ∀ j k,j≤k → A j k=0) (raw : zeroSpace A 6≤ghostSpace b)
    {i : Fin 18} (live : b i≠0) (nonzero : nodes A i≠0)
    (first : ∀ j < i,b j≠0 → nodes A j=0) :
    3≤(originalRawNonzeroDonorClocks A b i).card := by
  classical
  let S := originalRawNonzeroDonorClocks A b i
  by_contra! few
  change S.card<3 at few
  have covers : ∃ a z : K,∀ q∈S,q=a ∨ q=z := by
    have cases : S.card=0 ∨ S.card=1 ∨ S.card=2 := by omega
    rcases cases with none|one|two
    · refine ⟨0,0,?_⟩
      intro q atS
      rw [Finset.card_eq_zero.mp none] at atS
      simp at atS
    · obtain ⟨a,e⟩ := Finset.card_eq_one.mp one
      refine ⟨a,a,fun q h=>Or.inl ?_⟩
      simpa only [e,Finset.mem_singleton] using h
    · obtain ⟨a,z,_,e⟩ := Finset.card_eq_two.mp two
      exact ⟨a,z,fun q h=>by simpa only [e,Finset.mem_insert,Finset.mem_singleton] using h⟩
  obtain ⟨a,z,classify⟩ := covers
  refine entirely_raw_nonzero_living_two_predecessor_values_false strict raw live nonzero a z ?_
  intro j before
  by_cases cj : nodes A j=0
  · exact Or.inl cj
  · have bj : b j=0 := by
      by_contra jl
      exact cj (first j before jl)
    have here : nodes A j∈S := by
      change nodes A j∈(Finset.univ.filter (fun k=>k < i ∧ b k=0 ∧ nodes A k≠0)).image (nodes A)
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,before,bj,cj⟩,rfl⟩
    exact Or.inr (classify _ here)

/-- The actual first such row exists in every original order-twelve
tableau: the first ordinary bush moment cannot vanish. -/
theorem actual_entirely_raw_nonzero_living_cut
    (strict : ∀ j k,j≤k → A j k=0) (ho : HasOrder 12 A b) (raw : zeroSpace A 6≤ghostSpace b) :
    ∃ i : Fin 18,b i≠0 ∧ nodes A i≠0 ∧
      (∀ j < i,b j≠0 → nodes A j=0) ∧
      3≤(originalRawNonzeroDonorClocks A b i).card := by
  classical
  let L := Finset.univ.filter (fun i : Fin 18=>b i≠0 ∧ nodes A i≠0)
  have nonempty : L.Nonempty := by
    by_contra none
    have pair (i : Fin 18) : b i*nodes A i=0 := by
      by_contra neq
      obtain ⟨bi,ci⟩ := mul_ne_zero_iff.mp neq
      exact none ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bi,ci⟩⟩
    have sum : (∑ i,b i*nodes A i)=0 := Finset.sum_eq_zero (fun i _=>pair i)
    have m := ho.bushy_moment 1 (by decide)
    change ((2:ℕ):K)*(∑ i,b i*(nodes A i)^1)=1 at m
    simp only [pow_one,sum,mul_zero] at m
    exact zero_ne_one m
  let i := L.min' nonempty
  have hi := Finset.mem_filter.mp (L.min'_mem nonempty)
  have first (j : Fin 18) (lt : j < i) (live : b j≠0) : nodes A j=0 := by
    by_contra nonzero
    have hj : j∈L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,live,nonzero⟩
    exact (not_le_of_gt lt) (L.min'_le j hj)
  exact ⟨i,hi.2.1,hi.2.2,first,
    entirely_raw_first_nonzero_living_has_three_ghost_clocks strict raw hi.2.1 hi.2.2 first⟩

#print axioms entirely_raw_nonzero_living_two_predecessor_values_false
#print axioms entirely_raw_first_nonzero_living_has_three_ghost_clocks
#print axioms actual_entirely_raw_nonzero_living_cut

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
