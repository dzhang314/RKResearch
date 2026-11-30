module

public import SDIRKSevenThreeSlotMask
public import SDIRKSevenRepeatProgram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Every literal hit forces its two-rear determinant -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.MixedResidue
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
def repeatRearModel (z v : K) (i : Fin 3) : K :=
  match i.val with
  | 0 => z-1-2*v
  | 1 => z-1-v
  | _ => z-1

abbrev repeatPhysicalRear (i : Fin 3) : Fin 8 := i.succ.natAdd 4

omit [CharZero K] in
def pureFixed (z v a c : K) (i : Fin 6) : K :=
  match i.val with
  | 0 => 1
  | 1 => a
  | 2 => c
  | 3 => repeatRearModel z v 0
  | 4 => repeatRearModel z v 1
  | _ => repeatRearModel z v 2

omit [CharZero K] in
def pureHeadKap (u : K) : K := (1+u)*(3-u)-2

/-- The original weighted data, with only scalar reorientation in A/Z.
The fixed-site census and arithmetic scale refer to physical stages. -/
structure MixedRepeatRead (z v u a c σ : K) (M : K[X] →ₗ[K] K) (H : K → K)
    (x b g : Fin 8 → K) : Prop where
  clock₀ : x 0=1
  clock₁ : x 1=1+u
  clock₂ : x 2=3-u
  clock₃ : x 3=a
  clock₄ : x 4=c
  clockRear : ∀ i:Fin 3,x (repeatPhysicalRear i)=repeatRearModel z v i
  ne₀ : u ≠ 0
  ne₁ : u ≠ 1
  ne₂ : u ≠ 2
  mass : ∀ j:Nat,j<7 → (∑ i:Fin 8,b i*(x i)^j)=M (X^j)
  seed : ∀ j:Nat,j<5 → (∑ i:Fin 8,(b i*g i)*(x i)^j)=0
  seed₀ : g 0=1
  seed₁ : g 1=pureHeadKap u
  seed₂ : g 2=pureHeadKap u
  rear : ∀ i:Fin 3,g (repeatPhysicalRear i)=σ*H (z-repeatRearModel z v i)

private theorem fixed_slot_census :
    ∀ i:Fin 8,(i=1∨i=2)∨∃ j:Fin 6,i=fixedSlot j := by decide

private theorem fixed_slot_inj : Function.Injective fixedSlot := by decide

private theorem fixed_slot_off_heads (j : Fin 6) : fixedSlot j ≠ 1 ∧ fixedSlot j ≠ 2 :=
  (by decide : ∀ j:Fin 6,fixedSlot j ≠ 1 ∧ fixedSlot j ≠ 2) j

private theorem fixed_slot_rear : ∀ i:Fin 3,fixedSlot (i.natAdd 3)=repeatPhysicalRear i := by decide

private theorem list_has_mask (j i : Fin 6) (h0 : i ≠ 0) (hj : i ≠ j) : i∈keepMask j :=
  (by decide : ∀ j i:Fin 6,i ≠ 0 → i ≠ j → i∈keepMask j) j i h0 hj

private theorem list_mask_length (i : Fin 6) (hi : i ≠ 0) : (keepMask i).length=4 :=
  (by decide : ∀ i:Fin 6,i ≠ 0 → (keepMask i).length=4) i hi

private theorem split_indices₀ (i : Fin 6) (hi : i ≠ 0) :
    (i::keepMask i).Perm (keepExcept 0) :=
  (by decide : ∀ i:Fin 6,i ≠ 0 → (i::keepMask i).Perm (keepExcept 0)) i hi

private theorem split_indicesᵣ (i : Fin 6) (hi : i ≠ 0) :
    (0::keepMask i).Perm (keepExcept i) :=
  (by decide : ∀ i:Fin 6,i ≠ 0 → (0::keepMask i).Perm (keepExcept i)) i hi

private theorem split_indicesₕ (i : Fin 6) (hi : i ≠ 0) :
    (0::i::keepMask i).Perm bankIndices :=
  (by decide : ∀ i:Fin 6,i ≠ 0 → (0::i::keepMask i).Perm bankIndices) i hi

private theorem chosen_pair (j : Fin 6) :
    3 ≤ (repeatPair j).1.val ∧ 3 ≤ (repeatPair j).2.val ∧
      (repeatPair j).1 ≠ j ∧ (repeatPair j).2 ≠ j :=
  (by decide : ∀ j:Fin 6,3 ≤ (repeatPair j).1.val ∧ 3 ≤ (repeatPair j).2.val ∧
    (repeatPair j).1 ≠ j ∧ (repeatPair j).2 ≠ j) j

theorem testedHits_of_ne_zero (i : Fin 6) (hi : i ≠ 0) : i∈testedHits :=
  (by decide : ∀ i:Fin 6,i ≠ 0 → i∈testedHits) i hi

private theorem bank_pair_mem (i j : Fin 6) (h : i<j) : (i,j)∈bankPairs :=
  (by decide : ∀ i j:Fin 6,i<j → (i,j)∈bankPairs) i j h

def repeatPoly (f : Fin 6 → K) (ids : List (Fin 6)) : K[X] :=
  (ids.map (fun i=>X-C (f i))).prod

omit [CharZero K] in
private theorem repeatPoly_cons (f : Fin 6 → K) (j : Fin 6) (l : List (Fin 6)) :
    repeatPoly f (j::l)=(X-C (f j))*repeatPoly f l := rfl

omit [CharZero K] in
private theorem repeatPoly_perm {f : Fin 6 → K} {l m : List (Fin 6)} (p : l.Perm m) :
    repeatPoly f l=repeatPoly f m :=
  (p.map (fun i=>X-C (f i))).prod_eq

private theorem repeatPoly_deg (f : Fin 6 → K) (l : List (Fin 6)) : (repeatPoly f l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [repeatPoly]
  | cons i l ih =>
    rw [repeatPoly_cons,List.length_cons,add_comm l.length]
    exact natDegree_mul_le_of_le (natDegree_X_sub_C_le _) ih

private theorem repeatPoly_root (f : Fin 6 → K) (l : List (Fin 6)) (j : Fin 6) (h : j∈l) :
    (repeatPoly f l).eval (f j)=0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rcases List.mem_cons.mp h with e|q
    · subst i; simp [repeatPoly_cons]
    · rw [repeatPoly_cons,eval_mul,ih q,mul_zero]

omit [CharZero K] in
def pureRepeatWk (M : K[X] →ₗ[K] K) (f : Fin 6 → K) : K :=
  M (repeatPoly f bankIndices)

omit [CharZero K] in
def pureRepeatCardinal (M : K[X] →ₗ[K] K) (f : Fin 6 → K) (k : K) (i : Fin 6) : K :=
  M ((X-C k)*repeatPoly f (keepExcept i))

omit [CharZero K] in
def pureRepeatComp (f : Fin 6 → K) (j : Fin 6) : K := 4-f j

omit [CharZero K] in
def pureRepeatKap (f : Fin 6 → K) (j : Fin 6) : K := f j*pureRepeatComp f j-2

omit [CharZero K] in
def pureRepeatU (M : K[X] →ₗ[K] K) (f : Fin 6 → K) (j i : Fin 6) : K :=
  let k := pureRepeatComp f j
  (k-f i)*pureRepeatCardinal M f k 0+(f i-1)*pureRepeatKap f j*pureRepeatWk M f

omit [CharZero K] in
def pureRepeatV (M : K[X] →ₗ[K] K) (H : K → K) (z : K) (f : Fin 6 → K) (j i : Fin 6) : K :=
  H (z-f i)*pureRepeatCardinal M f (pureRepeatComp f j) i

omit [CharZero K] in
def pureRepeatDet (M : K[X] →ₗ[K] K) (H : K → K) (z : K) (f : Fin 6 → K) (j : Fin 6) : K :=
  let p := repeatPair j
  pureRepeatU M f j p.1*pureRepeatV M H z f j p.2-pureRepeatU M f j p.2*pureRepeatV M H z f j p.1

omit [CharZero K] in
private theorem read_fixed₀ (z v a c : K) : pureFixed z v a c 0=1 := rfl

omit [CharZero K] in
private theorem read_fixed_rear (z v a c : K) (i : Fin 3) :
    pureFixed z v a c (i.natAdd 3)=repeatRearModel z v i := by
  fin_cases i <;> rfl

private theorem clock_fixed {z v u a c σ : K} {M : K[X] →ₗ[K] K} {H : K → K}
    {x b g : Fin 8 → K} (h : MixedRepeatRead z v u a c σ M H x b g) (j : Fin 6) :
    x (fixedSlot j)=pureFixed z v a c j := by
  have e₀ : x (fixedSlot 0)=pureFixed z v a c 0 := h.clock₀
  have e₁ : x (fixedSlot 1)=pureFixed z v a c 1 := h.clock₃
  have e₂ : x (fixedSlot 2)=pureFixed z v a c 2 := h.clock₄
  have er (i : Fin 3) : x (fixedSlot (i.natAdd 3))=pureFixed z v a c (i.natAdd 3) := by
    rw [fixed_slot_rear,read_fixed_rear]
    exact h.clockRear i
  fin_cases j
  exacts [e₀,e₁,e₂,er 0,er 1,er 2]

private theorem rear_fixed {z v u a c σ : K} {M : K[X] →ₗ[K] K} {H : K → K} {x b g : Fin 8 → K}
    (h : MixedRepeatRead z v u a c σ M H x b g) (i : Fin 6) (ri : 3 ≤ i.val) :
    g (fixedSlot i)=σ*H (z-pureFixed z v a c i) := by
  have t (j : Fin 3) :
      g (fixedSlot (j.natAdd 3))=σ*H (z-pureFixed z v a c (j.natAdd 3)) := by
    rw [fixed_slot_rear,read_fixed_rear]
    exact h.rear j
  fin_cases i
  · norm_num at ri
  · norm_num at ri
  · norm_num at ri
  · exact t 0
  · exact t 1
  · exact t 2

private theorem other_head_index {l k i : Fin 8} (head : (l=1∧k=2)∨(l=2∧k=1))
    (hi : i=1∨i=2) (hk : i ≠ k) : i=l := by
  rcases head with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hi with rfl|rfl
  all_goals first | rfl | exact False.elim (hk rfl)

set_option maxHeartbeats 2600000 in
/-- One hit already forces this determinant, even if the companion
also repeats a clock. Both tested rear stages avoid the primary hit.
No extra double-hit guard or assumed distinctness is needed here. -/
theorem repeatDet_zero_of_literal_hit {z v u a c σ : K} {M : K[X] →ₗ[K] K} {H : K → K} {x b g : Fin 8 → K}
    (h : MixedRepeatRead z v u a c σ M H x b g) (j : Fin 6) (j0 : j ≠ 0)
    (l k : Fin 8) (head : (l=1∧k=2)∨(l=2∧k=1))
    (hit : x l=pureFixed z v a c j) :
    pureRepeatDet M H z (pureFixed z v a c) j=0 := by
  let f := pureFixed z v a c
  let y := pureRepeatComp f j
  have X₀ : x 0=1 := h.clock₀
  have X₁ : x 1=1+u := h.clock₁
  have X₂ : x 2=3-u := h.clock₂
  have Xf (i : Fin 6) : x (fixedSlot i)=f i := clock_fixed h i
  have xy : x k=y := by
    have s : x l+x k=4 := by
      rcases head with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [X₁,X₂] <;> ring
    rw [hit] at s
    change x k=pureRepeatComp f j
    unfold pureRepeatComp
    linear_combination s
  have gy : g k=pureRepeatKap f j := by
    have t : g k=pureHeadKap u := by rcases head with ⟨_,rfl⟩|⟨_,rfl⟩
                                              <;> first | exact h.seed₂ | exact h.seed₁
    have p : x l*x k=(1+u)*(3-u) := by
      rcases head with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [X₁,X₂] <;> ring
    rw [hit,xy] at p
    rw [t,pureRepeatKap,pureHeadKap]
    exact congrArg (fun s : K=>s-2) p.symm
  have ko : (0:Fin 8) ≠ k := by rcases head with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have both (i : Fin 6) (ri : 3 ≤ i.val) (ij : i ≠ j) :
      pureRepeatU M f j i=(y-1)*σ*pureRepeatV M H z f j i := by
    have i0 : i ≠ 0 := by
      intro e
      subst i
      norm_num at ri
    let F := repeatPoly f (keepMask i)
    have deg : F.natDegree ≤ 4 := by
      have p := repeatPoly_deg f (keepMask i)
      exact p.trans_eq (list_mask_length i i0)
    have or' : (0:Fin 8) ≠ fixedSlot i := by
      intro q
      exact i0 (fixed_slot_inj q.symm)
    have kr : k ≠ fixedSlot i := by
      have nh := fixed_slot_off_heads i
      rcases head with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact nh.2.symm
      · exact nh.1.symm
    have vanish (p : Fin 8) (po : p ≠ 0) (pk : p ≠ k) (pr : p ≠ fixedSlot i) :
        F.eval (x p)=0 := by
      rcases fixed_slot_census p with head_p|⟨s,rfl⟩
      · rw [other_head_index head head_p pk,hit]
        exact repeatPoly_root f (keepMask i) j (list_has_mask i j j0 ij.symm)
      · have s0 : s ≠ 0 := by intro e; subst s; exact po rfl
        have si : s ≠ i := fun e=>pr (congrArg fixedSlot e)
        rw [Xf]
        exact repeatPoly_root f (keepMask i) s (list_has_mask i s s0 si)
    have f0 : f 0=1 := read_fixed₀ z v a c
    have b0 : repeatPoly f (keepExcept 0)=(X-C (f i))*F :=
      (repeatPoly_perm (split_indices₀ i i0)).symm
    have br : repeatPoly f (keepExcept i)=(X-C (f 0))*F :=
      (repeatPoly_perm (split_indicesᵣ i i0)).symm
    have bk : repeatPoly f bankIndices=(X-C (f 0))*((X-C (f i))*F) :=
      (repeatPoly_perm (split_indicesₕ i i0)).symm
    have w0 : pureRepeatCardinal M f y 0=M (maskCardinal F y (f i)) := by
      rw [pureRepeatCardinal,b0,maskCardinal,mul_assoc]
    have wk : pureRepeatWk M f=M (maskCardinal F 1 (f i)) := by
      rw [pureRepeatWk,bk,f0,maskCardinal,mul_assoc]
    have wr : pureRepeatCardinal M f y i=M (maskCardinal F 1 y) := by
      rw [pureRepeatCardinal,br,f0,maskCardinal]
      apply congrArg (M)
      ring
    have e := literal_three_slot_mask M x b g F deg 0 k (fixedSlot i) ko or' kr vanish h.mass h.seed
    dsimp only at e
    rw [X₀,xy,Xf,h.seed₀,gy,rear_fixed h i ri,←w0,←wk,←wr] at e
    change (y-f i)*pureRepeatCardinal M f y 0+(f i-1)*pureRepeatKap f j*pureRepeatWk M f =
      (y-1)*σ*(H (z-f i)*pureRepeatCardinal M f y i)
    linear_combination e
  obtain ⟨h₁,h₂,ne₁,ne₂⟩ := chosen_pair j
  rw [pureRepeatDet]
  exact literal_pair_of_mask_reads (both _ h₁ ne₁) (both _ h₂ ne₂)

/-- The five physical tests exclude every non-origin head hit, and the
Z chronology already excludes the origin and head-to-head collisions. -/
theorem injective_of_repeat_gates {z v u a c σ : K} {M : K[X] →ₗ[K] K} {H : K → K} {x b g : Fin 8 → K}
    (h : MixedRepeatRead z v u a c σ M H x b g)
    (sep : Function.Injective (pureFixed z v a c))
    (finite : ∀ i:Fin 6,i ≠ 0 → pureRepeatDet M H z (pureFixed z v a c) i ≠ 0) :
    Function.Injective x := by
  let f := pureFixed z v a c
  have X₁ : x 1=1+u := h.clock₁
  have X₂ : x 2=3-u := h.clock₂
  have Xf (i : Fin 6) : x (fixedSlot i)=f i := clock_fixed h i
  have ne12 : x 1 ≠ x 2 := by
    intro e
    apply h.ne₁
    rw [X₁,X₂] at e
    linear_combination (1/2:K)*e
  have nh (i : Fin 8) (hi : i=1∨i=2) (j : Fin 6) : x i ≠ f j := by
    intro hit
    have j0 : j ≠ 0 := by
      intro e
      subst j
      rw [show f 0=1 from read_fixed₀ z v a c] at hit
      rcases hi with rfl|rfl
      · apply h.ne₀; rw [X₁] at hit; linear_combination hit
      · apply h.ne₂; rw [X₂] at hit; linear_combination -hit
    apply finite j j0
    rcases hi with rfl|rfl
    · exact repeatDet_zero_of_literal_hit h j j0 1 2 (Or.inl ⟨rfl,rfl⟩) hit
    · exact repeatDet_zero_of_literal_hit h j j0 2 1 (Or.inr ⟨rfl,rfl⟩) hit
  intro i j eq
  rcases fixed_slot_census i with a₁|⟨p,rfl⟩ <;> rcases fixed_slot_census j with a₂|⟨q,rfl⟩
  · rcases a₁ with rfl|rfl <;> rcases a₂ with rfl|rfl
    all_goals first | rfl | exact (ne12 eq).elim | exact (ne12 eq.symm).elim
  · exact (nh i a₁ q (eq.trans (Xf q))).elim
  · exact (nh j a₂ p (eq.symm.trans (Xf p))).elim
  · exact congrArg fixedSlot (sep ((Xf p).symm.trans (eq.trans (Xf q))))

#print axioms repeatDet_zero_of_literal_hit
#print axioms injective_of_repeat_gates

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
