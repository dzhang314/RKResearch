module

public import RKCert.ReviewedNative.GradedChainCausalSections
public import RKCert.ReviewedNative.GradedForwardQuarticPivots
public import RKCert.ReviewedNative.SDIRK8NineJointDelay

@[expose] public section

/-! Both ordered windows are obtained from the same original nine-edge
chain. The signed window is a row of the original transpose, with no
inverse individual output weights. -/
namespace RKResearch.Certified.Graded.DepthNine.Frame
open GradedPathHeight CausalFour ShiftedWords FrontRead RearRead
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def back (i : Fin 10) : Fin 10:=⟨9-i.val,by omega⟩
theorem back_back (i : Fin 10) : back (back i)=i := by
  apply Fin.ext
  change 9-(9-i.val)=i.val
  have :=i.isLt
  omega

def rearSites (F : Frame A b g) (i : Fin 10) := F.spine.node (back i)

theorem original_edge_precedes (F : Frame A b g) {i j : Fin 10}
    (tap : edgeMatrix A g (F.spine.node i) (F.spine.node j)≠0) : j < i := by
  have q:=(F.cover.raises _ _ (F.alone i).1 tap).2
  rw [(F.alone i).2.1,(F.alone j).2.1] at q
  exact q

def frontChain (F : Frame A b g) : Chain (hop A g) F.spine.node where
  edge:=edgeMatrix A g
  read _ _:=rfl
  prior _ _ e:=original_edge_precedes F e
  inj:=F.spine.node.injective
  onto:=F.all

def rearChain (F : Frame A b g) : Chain (reverseStep A g) F.rearSites where
  edge:=fun i j=>edgeMatrix A g j i
  read:=reverseStep_edges A g
  prior i j e:=by
    have q:=original_edge_precedes F e
    change (9-i.val) < 9-j.val at q
    change j.val < i.val
    have :=i.isLt
    have :=j.isLt
    omega
  inj:=by
    intro i j eq
    have q:=F.spine.node.injective eq
    exact (back_back i).symm.trans ((congrArg back q).trans (back_back j))
  onto:=by
    intro i
    obtain ⟨k,rfl⟩:=F.all i
    exact ⟨back k,congrArg F.spine.node (back_back k)⟩

end RKResearch.Certified.Graded.DepthNine.Frame
