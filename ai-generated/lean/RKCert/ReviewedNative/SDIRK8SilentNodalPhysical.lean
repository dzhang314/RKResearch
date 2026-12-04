module

public import RKCert.ReviewedNative.SDIRK8SilentNodalElimination
public import RKCert.ReviewedNative.SDIRK8FifthTapPhysicalCoordinates
public import RKCert.ReviewedNative.SDIRK8NineVerticalClocks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The actual seven affine factors in physical order: forward vertical end.
Neither clock separation nor individual output weights are assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
open GradedPathHeight GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes CubicReads RearRead DepthEight.ShortFace
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def OpeningSilent (F : Frame A b g) : Prop :=
  b (F.spine.node 0)=0 ∧ b (F.spine.node 1)=0 ∧ b (F.spine.node 2)=0

omit [CharZero K] in
theorem central (F : Frame A b g) (d : CellData) (v : K)
    (fixed : ∀ k j,d k false j true=[])
    (tab : ∀ a,litCell true g F.t F.u a=modelTable d g v a)
    (cal : Calibrated F (frontVertical g F.t) (regular g (nodes A (F.spine.node 6)))) :
    let a:=1-nodes A (F.spine.node 6)
    first d g v a .mass*nodes A (F.spine.node 4)=first d g v a .clock ∧
      column d g v .mass*nodes A (F.spine.node 5)=column d g v .clock:=by
  let a:=1-nodes A (F.spine.node 6)
  let T:=table g F.t F.u (frontVertical g F.t) (regular g (nodes A (F.spine.node 6)))
  have mm (k : Kind) (i j : Bool) : modelTable d g v a k i j=40320*T (kindWord g k) i j:=by
    rw [←tab]
    cases k <;> simp [a,T,litCell,orientedTable,kindWord]
  have f:=Fifth.untouched d fixed g v a
  have rm (k : Kind) : first d g v a k=(40320:K)^2*rowCross (T [.hop g]) (T (kindWord g k)):=by
    simp only [first,f,mm,rowCross,kindWord];ring
  have cm (k : Kind) : column d g v k=(40320:K)^2*colCross (T [.hop g]) (T (kindWord g k)):=by
    simp only [column,colCross,f,mm,kindWord];ring
  have r:=cal.1.row
  have c:=cal.1.column
  change rowCross (T [.hop g]) (T [.mark 0])=nodes A (F.spine.node 4)*rowCross (T [.hop g]) (T []) at r
  change colCross (T [.hop g]) (T [.mark 0])=nodes A (F.spine.node 5)*colCross (T [.hop g]) (T []) at c
  change first d g v a .mass*_=first d g v a .clock ∧ _
  rw [rm,rm,cm,cm]
  simp only [kindWord,r,c];constructor <;> ring

theorem nodal_support (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) (d : CellData) (q : K)
    (third : nodes A (F.spine.node 3)=q) (fixed : ∀ k j,d k false j true=[])
    (tab : ∀ a,litCell true g F.t F.u a=modelTable d g (F.u/g) a)
    (cal : Calibrated F (frontVertical g F.t) (regular g (nodes A (F.spine.node 6))))
    (sil : OpeningSilent F) :
    AffineNodal.cleared (factors d g (F.u/g) q (1-nodes A (F.spine.node 6))) 1=0:=by
  let v:=F.u/g
  let a:=1-nodes A (F.spine.node 6)
  have roots (x : K) : AffineNodal.factors (factors d g v q a) x=0 ↔
      first d g v a .mass*x=first d g v a .clock ∨ x=1-a ∨ x=q ∨
      column d g v .mass*x=column d g v .clock ∨ x=1-g*(1+2*v) ∨ x=1-g*(1+v) ∨ x=1-g:=by
    simp [factors,tail,AffineNodal.factors,mul_eq_zero,sub_eq_zero]
  obtain ⟨middle4,middle5⟩:=central F d v fixed tab cal
  have pv : v*g=F.u:=div_mul_cancel₀ _ ng
  have r7 : nodes A (F.spine.node 7)=1-g*(1+2*v):=by
    have h:=e.rear_clock
    change 1-g-nodes A (F.spine.node 7)=2*F.u at h
    linear_combination -h+2*pv
  have r8 : nodes A (F.spine.node 8)=1-g*(1+v):=by
    have h : nodes A (F.spine.node 8)=1-g-F.u:=by unfold Frame.u rearShift;ring
    linear_combination h+pv
  have r9 : nodes A (F.spine.node 9)=1-g:=
    (sink_data o F.width.le lo g ng hd (top_sink F.cover (cover_full o F.width.le lo ng hd F.cover)
      (F.alone 9).2.1)).2
  apply AffineNodal.support_obstruction o _ (by change 7≤7;decide)
  intro i
  obtain ⟨j,rfl⟩:=F.all i
  fin_cases j
  · exact Or.inl sil.1
  · exact Or.inl sil.2.1
  · exact Or.inl sil.2.2
  all_goals apply Or.inr;apply (roots _).2
  · exact Or.inr (Or.inr (Or.inl third))
  · exact Or.inl middle4
  · exact Or.inr (Or.inr (Or.inr (Or.inl middle5)))
  · exact Or.inr (Or.inl (by dsimp [a];ring))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r7))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r8)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr r9)))))

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Silent
