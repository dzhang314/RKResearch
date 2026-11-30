module

public import RealStages

@[expose] public section

namespace ERK12Native.Attach
open RKResearch RawFold PhysicalSource SourceBudget Finset
open ERK12Native.Root
open scoped Matrix

set_option maxRecDepth 15000
set_option maxHeartbeats 500000

theorem finite_list (n : Nat) (f : Nat→ℝ) :
    (∑ i : Fin n,f i.val)=((List.range n).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,List.range_succ,List.map_append,
      List.sum_append,List.map_singleton,List.sum_singleton,ih]

theorem support_sum (n : Nat) (is : List Nat) (f : Nat→ℝ)
    (hN : is.Nodup) (hb : ∀ i∈is,i<n) (hz : ∀ i<n,i∉is→f i=0) :
    (is.map f).sum = ∑ i : Fin n,f i.val := by
  rw [←List.sum_toFinset f hN,Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (hb i (List.mem_toFinset.mp hi))
  · intro i hi hnot
    exact hz i (Finset.mem_range.mp hi) (fun hj=>hnot (List.mem_toFinset.mpr hj))

theorem real_nat_int (j : Nat) : (Int.cast (Int.ofNat j):ℝ)=(j:ℝ) := by
  exact Int.cast_natCast j

theorem U_read {v s : ℝ} (r : RootAt v s) : U v s=I v s-T v s*E v s := by
  funext i k
  have read0 := actual_moment r i.val k.val i.isLt k.isLt
  obtain ⟨hn,hb⟩ := support_values i.val i.isLt
  have readSum := support_sum 20 (packet i.val).support
    (fun j=>(tail i.val j).value v s*((rawClock j).value v s)^k.val) hn hb
    (fun j hj hnot=>by rw [tail_outside r i.val j i.isLt hj hnot,zero_mul])
  rw [readSum,real_nat_int] at read0
  change U v s i k = I v s i k - (T v s * E v s) i k
  rw [Matrix.mul_apply]
  simpa only [U,I,C,T,E,dotProduct,Int.cast_natCast] using read0

theorem B_read {v s : ℝ} (r : RootAt v s) : B v s=U v s*D := by
  funext i j
  have h := actual_entry r i.val j.val i.isLt j.isLt
  simp only [Int.cast_two] at h
  have hs := finite_list 5 (fun k => ((headD k j.val:ℝ)/2)*((packet i.val).val k).value v s)
  rw [←hs] at h
  rw [Matrix.mul_apply]
  unfold B U D
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def L (v s : ℝ) : Matrix (Fin 20) (Fin 20) ℝ :=
  fun j i=>W v s i*T v s i j/W v s j

theorem weighted_L {v s : ℝ} (r : RootAt v s) (j i : Fin 20) :
    W v s j*L v s j i=W v s i*T v s i j := by
  have h : W v s j≠0 := weight_nonzero r j.val j.isLt
  unfold L
  field_simp

theorem actual_transpose {v s : ℝ} (r : RootAt v s) (a b : Fin 20→ℝ) :
    wt (W v s) a (T v s *ᵥ b)=wt (W v s) (L v s *ᵥ a) b := by
  simp only [wt,Matrix.mulVec_apply_eq_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  calc
    W v s i*a i*(T v s i j*b j) = a i*b j*(W v s i*T v s i j) := by ring
    _ = (W v s j*(L v s j i*a i))*b j := by rw [←weighted_L r]; ring

noncomputable def model {v s : ℝ} (r : RootAt v s) : Model (Fin 9) (Fin 20) where
  AF := AFront v s
  B := B v s
  T := T v s
  L := L v s
  b := W v s
  c := C v s
  evalD := fun f=>(E v s*D) *ᵥ f
  intD := fun f=>(I v s*D) *ᵥ f
  attached := by
    intro f
    rw [B_read r,U_read r,Matrix.sub_mul,Matrix.sub_mulVec,Matrix.mul_assoc,Matrix.mulVec_mulVec]
  transposed := actual_transpose r

end ERK12Native.Attach
#print axioms ERK12Native.Attach.model
