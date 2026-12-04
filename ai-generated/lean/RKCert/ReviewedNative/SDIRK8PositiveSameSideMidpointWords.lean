module

public import RKCert.ReviewedNative.SDIRK8NineActiveChainFrame
public import RKCert.ReviewedNative.SDIRK8TwoHeadTraceReversal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
open RKResearch GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words
open ShiftedWords ShiftedProbes DepthEight.Accelerated DepthEight.ShortFace
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

omit [CharZero K] in
private theorem disjoint_pair {N : Matrix (Fin s) (Fin s) K} {height left right : ℕ}
    (D : Profile N b height) {w v : Fin s→K} (hw : D.Row left w) (hv : D.Col right v)
    (h : left<right) : w ⬝ᵥ v=0 := by
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro i _
  by_contra ne
  have a := hw i (fun e=>ne (by rw [e,zero_mul]))
  have q := hv i a.1 (fun e=>ne (by rw [e,mul_zero]))
  omega

/-- When the first two possible forward head slots are midpoints,
the marked head starts at the next singleton. -/
theorem front_same_side_words (F : Frame A b g) (o : HasOrder 8 A b) (e : F.Ends)
    (p : nodes A (F.spine.node 3)=1/2) (q : nodes A (F.spine.node 4)=1/2)
    (mirror : nodes A (F.spine.node 5)+nodes A (F.spine.node 6)=1) :
    trace g F.t F.u [.mark (1/2),.hop g,.hop g]=0 ∧
      trace g F.t F.u [.mark (1/2),.mark (1/2),.hop g]+
        trace g F.t F.u [.mark (1/2),.hop g,.mark (1/2)]=0 := by
  let N := edgeMatrix A g
  let c := nodes A
  let R := F.rearHead
  let H := F.frontHead
  let X := Words.diag c (1/2) H
  let Z := Words.diag c (1/2) X
  let S := codiag c (1/2) R
  have colX : F.cover.Col 5 X := by
    intro i active live
    have hn : H i≠0 := fun h=>live (by simp only [X,Words.diag,h,mul_zero])
    have lo := e.front i active hn
    by_contra! hi
    have h : F.cover.level i=3 ∨ F.cover.level i=4 := by omega
    obtain j|j := h
    · have eq := (F.alone 3).2.2 i active j
      apply live
      simp only [X,Words.diag,c,eq,p,sub_self,zero_mul]
    · have eq := (F.alone 4).2.2 i active j
      apply live
      simp only [X,Words.diag,c,eq,q,sub_self,zero_mul]
  have colZ : F.cover.Col 5 Z := fun i active live => colX i active
    (fun z=>live (by simp only [Z,Words.diag,z,mul_zero]))
  have rowS : F.cover.Row 6 S := fun i live => e.rear i
    (fun z=>live (by change R i=0 at z; simp only [S,codiag,z,zero_mul]))
  have a : trace g F.t F.u [.mark (1/2),.hop g,.hop g]=R ⬝ᵥ fw N 2 X := by
    rw [←trace_true o _ _ _ _ (by change 3≤3; decide)]
    change R ⬝ᵥ act A (.hop g) (act A (.hop g) (act A (.mark (1/2)) H))=_
    rw [act_mark,act_hop,act_hop,fw_fw]
  have b : trace g F.t F.u [.mark (1/2),.mark (1/2),.hop g]=R ⬝ᵥ fw N 1 Z := by
    rw [←trace_true o _ _ _ _ (by change 3≤3; decide)]
    change R ⬝ᵥ act A (.hop g) (act A (.mark (1/2)) (act A (.mark (1/2)) H))=_
    rw [act_mark,act_mark,act_hop]
  have d : trace g F.t F.u [.mark (1/2),.hop g,.mark (1/2)]=S ⬝ᵥ fw N 1 X := by
    rw [←trace_true o _ _ _ _ (by change 3≤3; decide)]
    change R ⬝ᵥ act A (.mark (1/2)) (act A (.hop g) (act A (.mark (1/2)) H))=_
    rw [act_mark,act_mark,act_hop,move_diag]
  refine ⟨a.trans (disjoint_pair F.cover e.rear (F.cover.col_power colX 2) (by decide)),?_⟩
  rw [b,d]
  unfold fw
  rw [F.cover.two_cut (n:=1) rfl (F.alone 5) (F.alone 6) e.rear colZ,
    F.cover.two_cut (n:=1) rfl (F.alone 5) (F.alone 6) rowS colX]
  simp only [Z,S,Words.diag,codiag,c,pow_one]
  linear_combination R (F.spine.node 6)*N (F.spine.node 6) (F.spine.node 5)*X (F.spine.node 5)*mirror

/-- The mirror placement uses the actual signed head, not a replacement
reverse tableau. Its ordinary-coordinate words are listed explicitly. -/
theorem rear_same_side_words (F : Frame A b g) (o : HasOrder 8 A b) (e : F.Ends)
    (p : nodes A (F.spine.node 6)=1/2) (q : nodes A (F.spine.node 5)=1/2)
    (mirror : nodes A (F.spine.node 3)+nodes A (F.spine.node 4)=1) :
    trace g F.t F.u [.hop g,.hop g,.mark (1/2)]=0 ∧
      trace g F.t F.u [.hop g,.mark (1/2),.mark (1/2)]+
        trace g F.t F.u [.mark (1/2),.hop g,.mark (1/2)]=0 := by
  let N := edgeMatrix A g
  let c := nodes A
  let R := F.rearHead
  let H := F.frontHead
  let S := codiag c (1/2) R
  let W := codiag c (1/2) S
  let X := Words.diag c (1/2) H
  have rowS : F.cover.Row 4 S := by
    intro i live
    have rn : R i≠0 := fun h=>live (by simp only [S,codiag,h,zero_mul])
    obtain ⟨active,lim⟩ := e.rear i rn
    refine ⟨active,?_⟩
    by_contra! hi
    have h : F.cover.level i=5 ∨ F.cover.level i=6 := by omega
    obtain j|j := h
    · have eq := (F.alone 5).2.2 i active j
      apply live
      simp only [S,codiag,c,eq,q,sub_self,mul_zero]
    · have eq := (F.alone 6).2.2 i active j
      apply live
      simp only [S,codiag,c,eq,p,sub_self,mul_zero]
  have rowW : F.cover.Row 4 W := fun i live => rowS i
    (fun z=>live (by simp only [W,codiag,z,zero_mul]))
  have colX : F.cover.Col 3 X := fun i active live=>e.front i active
    (fun z=>live (by change H i=0 at z; simp only [X,Words.diag,z,mul_zero]))
  have a : trace g F.t F.u [.hop g,.hop g,.mark (1/2)]=S ⬝ᵥ fw N 2 H := by
    rw [←trace_true o _ _ _ _ (by change 3≤3; decide)]
    change R ⬝ᵥ act A (.mark (1/2)) (act A (.hop g) (act A (.hop g) H))=_
    rw [act_mark,move_diag,act_hop,act_hop,fw_fw]
  have b : trace g F.t F.u [.hop g,.mark (1/2),.mark (1/2)]=W ⬝ᵥ fw N 1 H := by
    rw [←trace_true o _ _ _ _ (by change 3≤3; decide)]
    change R ⬝ᵥ act A (.mark (1/2)) (act A (.mark (1/2)) (act A (.hop g) H))=_
    rw [act_mark,move_diag,act_mark,move_diag,act_hop]
  have d : trace g F.t F.u [.mark (1/2),.hop g,.mark (1/2)]=S ⬝ᵥ fw N 1 X := by
    rw [←trace_true o _ _ _ _ (by change 3≤3; decide)]
    change R ⬝ᵥ act A (.mark (1/2)) (act A (.hop g) (act A (.mark (1/2)) H))=_
    rw [act_mark,act_mark,act_hop,move_diag]
  refine ⟨a.trans (disjoint_pair F.cover rowS (F.cover.col_power e.front 2) (by decide)),?_⟩
  rw [b,d]
  unfold fw
  rw [F.cover.two_cut (n:=1) rfl (F.alone 3) (F.alone 4) rowW e.front,
    F.cover.two_cut (n:=1) rfl (F.alone 3) (F.alone 4) rowS colX]
  simp only [W,S,X,Words.diag,codiag,c,pow_one]
  linear_combination R (F.spine.node 4)*(nodes A (F.spine.node 4)-1/2)*
    N (F.spine.node 4) (F.spine.node 3)*H (F.spine.node 3)*mirror

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
