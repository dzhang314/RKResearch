module

public import RKCert.ReviewedNative.DIRK11ReverseFourthColumn

@[expose] public section

/-! Complete the three old ghost columns by short square solves,
then use the physical origin taps only to close the five prescribed
column sums. No weighted equation is changed by either operation. -/
namespace RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13

open Polynomial
open scoped Polynomial Matrix BigOperators

def old (n : ℕ) (h : n≤3) : Fin n↪Stage :=
  ⟨fun j => ⟨j.val+5,by have := j.isLt; omega⟩,
    fun i j e => Fin.ext (by have h := congrArg Fin.val e; change i.val+5=j.val+5 at h; omega)⟩

@[simp] theorem old_val {n : ℕ} (h : n≤3) (i : Fin n) : (old n h i).val=i.val+5 := rfl

def ghosts : Fin 5↪Stage :=
  ⟨fun j => ⟨if j.val<3 then j.val+5 else j.val+6,by have := j.isLt; split <;> omega⟩,
    fun i j e => Fin.ext (by
      have h := congrArg Fin.val e
      change (if i.val<3 then i.val+5 else i.val+6)=(if j.val<3 then j.val+5 else j.val+6) at h
      split at h <;> split at h <;> omega)⟩

@[simp] theorem ghosts_val (j : Fin 5) :
    (ghosts j).val=(if j.val<3 then j.val+5 else j.val+6) := rfl

theorem old_ghost {n : ℕ} (h : n≤3) (j : Fin n) : old n h j∈Set.range ghosts := by
  have hj : j.val<3 := j.isLt.trans_le h
  refine ⟨⟨j.val,hj.trans (by decide : 3<5)⟩,Fin.ext ?_⟩
  simp only [ghosts_val,old_val,ite_eq_left hj]

/-- Reference row data and the two exact short-row completion rules.
The latter will be paid by the actual first and second markers. -/
structure GhostChart where
  x : Vec
  V : Vec
  base : Matrix Stage Stage ℝ
  target : Stage→Fin 3→ℝ
  oldV : ∀ j : Fin 3, V (old 3 (by decide) j)≠0
  oldGap : Function.Injective (x∘old 3 (by decide))
  firstSurplus : ∀ a : ℝ,
    dot (base 5) (power V x 0)+a=target 5 0 →
    ∀ k : Fin 3, dot (base 5) (power V x (k:ℕ))+a*(x 5)^(k:ℕ)=target 5 k
  secondSurplus : ∀ a b : ℝ,
    dot (base 6) (power V x 0)+a+b=target 6 0 →
    dot (base 6) (power V x 1)+a*x 5+b*x 6=target 6 1 →
    ∀ k : Fin 3, dot (base 6) (power V x (k:ℕ))+a*(x 5)^(k:ℕ)+b*(x 6)^(k:ℕ)=target 6 k
  fixedRead : ∀ i : Stage, (i.val<5 ∨ i=11) →
    ∀ k : Fin 3, dot (base i) (power V x (k:ℕ))=target i k

namespace GhostChart
variable (C : GhostChart)

private theorem old_inj (n : ℕ) (h : n≤3) : Function.Injective (C.x∘old n h) := by
  intro i j e
  let i' : Fin 3 := ⟨i.val,i.isLt.trans_le h⟩
  let j' : Fin 3 := ⟨j.val,j.isLt.trans_le h⟩
  have f : (C.x∘old 3 (by decide)) i'=(C.x∘old 3 (by decide)) j' := e
  exact Fin.ext (congrArg (fun t : Fin 3 => t.val) (C.oldGap f))

private theorem old_live (n : ℕ) (h : n≤3) (i : Fin n) :
    C.V (old n h i)*C.x (old n h i)^0≠0 := by
  let i' : Fin 3 := ⟨i.val,i.isLt.trans_le h⟩
  have e : old 3 (by decide) i'=old n h i := by apply Fin.ext; rfl
  rw [pow_zero,mul_one,←e]
  exact C.oldV i'

noncomputable def need (i : Stage) (k : Fin 3) :=
  C.target i k-dot (C.base i) (power C.V C.x (k:ℕ))

noncomputable def correctionN (i : Stage) (n : ℕ) (h : n≤3) : Vec :=
  taps (old n h) C.V C.x 0 (fun k : Fin n => C.need i ⟨k.val,k.isLt.trans_le h⟩)

noncomputable def correction (i : Stage) : Vec :=
  if i=5 then C.correctionN i 1 (by decide)
  else if i=6 then C.correctionN i 2 (by decide)
  else if 7 ≤ i.val ∧ i.val≤10 then C.correctionN i 3 (by decide)
  else 0

noncomputable def filled : Matrix Stage Stage ℝ := fun i => C.base i+C.correction i

private theorem corr_spec (i : Stage) (n : ℕ) (h : n≤3) (k : Fin n) :
    dot (C.correctionN i n h) (power C.V C.x (k:ℕ))=C.need i ⟨k.val,k.isLt.trans_le h⟩ := by
  simpa only [correctionN,Nat.add_zero] using
    taps_spec (old n h) C.V C.x 0 (fun k : Fin n => C.need i ⟨k.val,k.isLt.trans_le h⟩)
      (C.old_inj n h) (C.old_live n h) k

private theorem short1 (i : Stage) (k : ℕ) :
    dot (C.correctionN i 1 (by decide)) (power C.V C.x k)=
      ((C.correctionN i 1 (by decide)) 5*C.V 5)*(C.x 5)^k := by
  unfold correctionN taps
  have j0 : old 1 (by decide) (0:Fin 1)=(5:Stage) := rfl
  rw [←j0,place_on,dot_place,Fin.sum_univ_one]
  unfold power
  ring

private theorem short2 (i : Stage) (k : ℕ) :
    dot (C.correctionN i 2 (by decide)) (power C.V C.x k)=
      ((C.correctionN i 2 (by decide)) 5*C.V 5)*(C.x 5)^k+
      ((C.correctionN i 2 (by decide)) 6*C.V 6)*(C.x 6)^k := by
  unfold correctionN taps
  have j0 : old 2 (by decide) (0:Fin 2)=(5:Stage) := rfl
  have j1 : old 2 (by decide) (1:Fin 2)=(6:Stage) := rfl
  rw [←j0,←j1,place_on,place_on,dot_place,Fin.sum_univ_two]
  unfold power
  ring

private theorem filled_spec (i : Stage) (ni : i≠12) (k : Fin 3) :
    dot (C.filled i) (power C.V C.x (k:ℕ))=C.target i k := by
  by_cases h5 : i=5
  · subst i
    let a := (C.correctionN 5 1 (by decide)) 5*C.V 5
    have eq0 := C.corr_spec 5 1 (by decide) (0:Fin 1)
    rw [C.short1] at eq0
    change a*(C.x 5)^0=C.need 5 0 at eq0
    have h0 : dot (C.base 5) (power C.V C.x 0)+a=C.target 5 0 := by
      simp only [pow_zero,mul_one,need,Fin.val_zero] at eq0
      rw [eq0]; ring
    have u : C.correction 5=C.correctionN 5 1 (by decide) := by
      unfold correction
      rw [ite_eq_left (rfl : (5:Stage)=5)]
    rw [filled,dot_add,u,C.short1]
    exact C.firstSurplus a h0 k
  by_cases h6 : i=6
  · subst i
    let a := (C.correctionN 6 2 (by decide)) 5*C.V 5
    let b := (C.correctionN 6 2 (by decide)) 6*C.V 6
    have e0 := C.corr_spec 6 2 (by decide) (0:Fin 2)
    have e1 := C.corr_spec 6 2 (by decide) (1:Fin 2)
    rw [C.short2] at e0 e1
    change a*(C.x 5)^0+b*(C.x 6)^0=C.need 6 0 at e0
    change a*(C.x 5)^1+b*(C.x 6)^1=C.need 6 1 at e1
    have h0 : dot (C.base 6) (power C.V C.x 0)+a+b=C.target 6 0 := by
      simp only [pow_zero,mul_one,need,Fin.val_zero] at e0
      linear_combination e0
    have h1 : dot (C.base 6) (power C.V C.x 1)+a*C.x 5+b*C.x 6=C.target 6 1 := by
      simp only [pow_one,need,Fin.val_one] at e1
      linear_combination e1
    have u : C.correction 6=C.correctionN 6 2 (by decide) := by
      unfold correction
      rw [ite_eq_right h5,ite_eq_left (rfl : (6:Stage)=6)]
    rw [filled,dot_add,u,C.short2,←add_assoc]
    exact C.secondSurplus a b h0 h1 k
  by_cases h : 7 ≤ i.val ∧ i.val≤10
  · simp only [filled,dot_add,correction,ite_eq_right h5,ite_eq_right h6,ite_eq_left h]
    rw [C.corr_spec _ 3 (by decide) k]
    change _+C.need i k=_
    unfold need
    ring
  have c : i.val<5 ∨ i=11 := by
    have n5 : i.val≠5 := fun e => h5 (Fin.ext e)
    have n6 : i.val≠6 := fun e => h6 (Fin.ext e)
    have n12 : i.val≠12 := fun e => ni (Fin.ext e)
    have l := i.isLt
    by_cases m : i.val<5
    · exact Or.inl m
    · exact Or.inr (Fin.ext (by omega))
  simpa only [filled,correction,ite_eq_right h5,ite_eq_right h6,ite_eq_right h,add_zero] using C.fixedRead i c k

theorem correction_off (i j : Stage) (h : j∉Set.range (old 3 (by decide))) :
    C.correction i j=0 := by
  have gone (n : ℕ) (hn : n≤3) : C.correctionN i n hn j=0 := by
    apply taps_off
    rintro ⟨k,rfl⟩
    exact h ⟨⟨k.val,k.isLt.trans_le hn⟩,rfl⟩
  unfold correction
  split_ifs <;> simp [gone]

theorem correction_lower (i j : Stage) (h : i<j) : C.correction i j=0 := by
  have e : ∀ n (hn : n≤3), n+4 ≤ i.val → C.correctionN i n hn j=0 := by
    intro n hn I
    apply taps_off
    rintro ⟨k,rfl⟩
    have jj : i.val<(old n hn k).val := h
    rw [old_val] at jj
    have := k.isLt
    omega
  unfold correction
  by_cases h5 : i=5
  · subst i
    rw [ite_eq_left (rfl : (5:Stage)=5)]
    exact e 1 (by decide) (by decide)
  by_cases h6 : i=6
  · subst i
    rw [ite_eq_right h5,ite_eq_left (rfl : (6:Stage)=6)]
    exact e 2 (by decide) (by decide)
  by_cases hl : 7 ≤ i.val ∧ i.val≤10
  · simp only [ite_eq_right h5,ite_eq_right h6,ite_eq_left hl]
    exact e 3 (by decide) hl.1
  simp [h5,h6,hl]

/-- Completion does not modify any weighted input vector. -/
theorem filled_weighted (b : Vec) (nz : ∀ j : Fin 3, b (old 3 (by decide) j)=0)
    (k : ℕ) (i : Stage) :
    dot (C.filled i) (power b C.x k)=dot (C.base i) (power b C.x k) := by
  rw [filled,dot_add]
  show _+dot (C.correction i) _=_
  have z : dot (C.correction i) (power b C.x k)=0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j∈Set.range (old 3 (by decide))
    · obtain ⟨l,rfl⟩ := h
      simp [power,nz]
    · simp [C.correction_off i j h]
  rw [z,add_zero]

end GhostChart

/-- Only the origin row is changed, and only on the five unweighted
ghost columns. This is a reverse row here and a forward origin tap. -/
noncomputable def closeGhostColumns (N : Matrix Stage Stage ℝ) (x : Vec) : Matrix Stage Stage ℝ :=
  fun i j => if i=12 ∧ j∈Set.range ghosts then
    x 12-x j-∑ k ∈ Finset.univ.erase (12:Stage), N k j else N i j

theorem close_off (N : Matrix Stage Stage ℝ) (x : Vec) (i j : Stage)
    (h : i≠12 ∨ j∉Set.range ghosts) : closeGhostColumns N x i j=N i j := by
  unfold closeGhostColumns
  apply ite_eq_right
  intro e
  rcases h with h|h
  · exact h e.1
  · exact h e.2

theorem close_sum (N : Matrix Stage Stage ℝ) (x : Vec) (j : Stage)
    (h : j∈Set.range ghosts) : (∑ i, closeGhostColumns N x i j)=x 12-x j := by
  classical
  have e : (∑ i ∈ Finset.univ.erase (12:Stage), closeGhostColumns N x i j)=
      ∑ i ∈ Finset.univ.erase (12:Stage),N i j := by
    apply Finset.sum_congr rfl
    intro i hi
    exact close_off N x i j (Or.inl (Finset.ne_of_mem_erase hi))
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (12:Stage)),e,closeGhostColumns]
  simp only [true_and,ite_eq_left h]
  ring

theorem close_lower (N : Matrix Stage Stage ℝ) (x : Vec) (h : N.IsLowerTriangular) :
    (closeGhostColumns N x).IsLowerTriangular := by
  intro i j ij
  rw [close_off N x i j (Or.inl (fun e => by
    have h : i.val<j.val := ij
    rw [e] at h
    have := j.isLt
    omega))]
  exact h ij

theorem close_weighted (N : Matrix Stage Stage ℝ) (b x : Vec)
    (off : ∀ j : Fin 5, b (ghosts j)=0) (k : ℕ) (i : Stage) :
    dot (closeGhostColumns N x i) (power b x k)=dot (N i) (power b x k) := by
  unfold dot
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j∈Set.range ghosts
  · obtain ⟨v,rfl⟩ := h
    simp [power,off]
  · rw [close_off N x i j (Or.inr h)]

theorem GhostChart.final_V (C : GhostChart) (i : Stage) (ni : i≠12) (k : Fin 3) :
    dot (closeGhostColumns C.filled C.x i) (power C.V C.x (k:ℕ))=C.target i k := by
  have e : closeGhostColumns C.filled C.x i=C.filled i :=
    funext (fun j => close_off _ _ _ j (Or.inl ni))
  rw [e]
  exact C.filled_spec i ni k

end RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13

#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13.GhostChart.final_V
#print axioms RKResearch.Certified.Graded.DualMoment11.Jacobi.Reverse13.close_sum
