module

public import RKCert.ReviewedNative.MarkedQuadraturePooling
public import RKCert.ReviewedNative.SDIRK8NineFactorReads
public import RKCert.ReviewedNative.SDIRK8NineOriginalTripleGrids
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Pool only the repeated mass in the selected actual ordering. The
two rows at a repeated clock are not assumed equal stage functionals. -/
namespace RKResearch.Certified.Graded.DepthNine
open MarkedQuadrature RearRead FrontRead ShiftedWords CubicReads GradedPathHeight
open scoped Matrix
variable {K : Type*} [Field K]
def RepeatPhase (g t : K) (a : Fin 9) : Prop := (t=g ∧ a=1) ∨ (t=2*g ∧ a=0)

def PoolAt (a : Fin 9) (b c q : Fin 10→K) : Prop :=
  let j : Fin 10:=4
  Merged (mergeCoefficient j a b) (mergeCoefficient j a (b*q))
    (mergeCoefficient j a (b*(q*q))) (c ∘ j.succAbove)

namespace Frame
variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem front_repeat_site (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    ∃ a : Fin 9,RepeatPhase g F.t a ∧
      nodes A (F.spine.node 4)=nodes A (F.spine.node ((4:Fin 10).succAbove a)) := by
  rcases (F.lost_front_grid o lo ng hd h lost).2 with ⟨sh,site⟩|⟨sh,site⟩
  · refine ⟨1,Or.inl ⟨sh,rfl⟩,?_⟩
    change nodes A (F.spine.node 4)=nodes A (F.spine.node 1)
    change nodes A (F.spine.node 1)-g=g at sh
    linear_combination site-sh
  · refine ⟨0,Or.inr ⟨sh,rfl⟩,?_⟩
    change nodes A (F.spine.node 4)=nodes A (F.spine.node 0)
    have hit:=F.frontChain.window.zero (1:Fin s→K)
    rw [first_hop] at hit
    change nodes A (F.spine.node 0)-g*1=0 at hit
    rw [mul_one,sub_eq_zero] at hit
    exact site.trans hit.symm

theorem rear_repeat_site (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0) :
    ∃ a : Fin 9,RepeatPhase g F.u a ∧
      (1-nodes A) (F.rearSites 4)=(1-nodes A) (F.rearSites ((4:Fin 10).succAbove a)) := by
  rcases (F.lost_rear_grid o lo ng hd h lost).2 with ⟨sh,site⟩|⟨sh,site⟩
  · refine ⟨1,Or.inl ⟨sh,rfl⟩,?_⟩
    change 1-nodes A (F.spine.node 5)=1-nodes A (F.spine.node 8)
    change 1-g-nodes A (F.spine.node 8)=g at sh
    linear_combination site-sh
  · refine ⟨0,Or.inr ⟨sh,rfl⟩,?_⟩
    change 1-nodes A (F.spine.node 5)=1-nodes A (F.spine.node 9)
    have sink:=top_sink F.cover (cover_full o F.width.le lo ng hd F.cover) (F.alone 9).2.1
    have last:=(sink_data o F.width.le lo g ng hd sink).2
    linear_combination site+last

theorem front_pooled_marks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.frontHead (F.spine.node 3)=0) :
    ∃a : Fin 9,RepeatPhase g F.t a ∧ FourReads F.spine.node (D2 A) 1 g F.t ∧
      PoolAt a (b ∘ F.spine.node) (nodes A ∘ F.spine.node) (D2 A ∘ F.spine.node) := by
  obtain ⟨a,ph,hit⟩:=F.front_repeat_site o lo ng hd h lost
  let e:=Equiv.ofBijective F.spine.node ⟨F.spine.node.injective,F.all⟩
  have paid:=(ordinary_quadratic_paid o).relabel e
  exact ⟨a,ph,F.exact_front_factors o lo ng hd h lost,paid.merge 4 a hit⟩

theorem rear_pooled_marks (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (h : F.Ends) (lost : F.rearHead (F.spine.node 6)=0)
    (detected : b*D2 A≠0) :
    ∃(q : Fin s→K)(a : Fin 9),b*q=signedSecond A b ∧ RepeatPhase g F.u a ∧
      FourReads F.rearSites (b*q) b g F.u ∧ PoolAt a (b ∘ F.rearSites) ((1-nodes A) ∘ F.rearSites) (q ∘ F.rearSites) := by
  obtain ⟨a,ph,hit⟩:=F.rear_repeat_site o lo ng hd h lost
  have sink:=top_sink F.cover (cover_full o F.width.le lo ng hd F.cover) (F.alone 9).2.1
  obtain ⟨q,marks,signed⟩:=detected_signed_mark o F.width.le lo ng hd sink detected
  let e:=Equiv.ofBijective F.rearSites ⟨F.rearChain.inj,F.rearChain.onto⟩
  exact ⟨q,a,signed,ph,signed.symm ▸ (F.exact_rear_factors o lo ng hd h lost),(marks.relabel e).merge 4 a hit⟩

end Frame
end RKResearch.Certified.Graded.DepthNine
