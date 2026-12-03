module

public import RKCert.ReviewedNative.GradedForwardQuarticPivots
public import RKCert.ReviewedNative.SDIRK8AcceleratedWordActions
public import RKCert.ReviewedNative.SDIRK8SignedFourthProgram
public import RKCert.ReviewedNative.GradedCausalFourReads

@[expose] public section

/-! A true forward head is an ordinary grade-two input; the genuine
signed head annihilates every grade-five zero-profile input. In
particular both of their Volterra images have their proper grade,
without imposing a signed product law. -/
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open RearRead FrontRead CubicReads FiniteRootedTree CausalFour
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

omit [CharZero K] in
theorem high_is_two (A : Matrix (Fin s) (Fin s) K) (g t : K) :
    high A g t∈treeSpace A 2 := by
  have one : (1:Fin s→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  have nx:=hop_tree g one
  have eq : high A g t=slope g t • mark A (g+t) (hop A g 1)-feedCoefficient g t • hop A g (hop A g 1):=by
    funext i
    change _=slope g t*((nodes A i-(g+t)*1)*_)-feedCoefficient g t*_
    rw [mul_one]
    rfl
  rw [eq]
  exact (treeSpace A 2).sub_mem ((treeSpace A 2).smul_mem _ (mark_tree (g+t) nx))
    ((treeSpace A 2).smul_mem _ (hop_tree g nx))

theorem low_is_clean (o : HasOrder 8 A b) (g t : K) : cleanTest A 5 (low A b g t) := by
  have mb : cleanTest A 6 (reverseStep A g b):=clean_step g (clean_seed o (by decide))
  have marked:=clean_mark (g+t) mb
  have twice:=clean_step g mb
  have eq : low A b g t=slope g t • reverseMark A (g+t) (reverseStep A g b)-
      feedCoefficient g t • reverseStep A g (reverseStep A g b):=by
    funext i
    change slope g t*(reverseStep A g b i*((1-nodes A i)-(g+t)))-feedCoefficient g t*_=_
    change _=slope g t*((1-(g+t)-nodes A i)*reverseStep A g b i)-feedCoefficient g t*_
    ring
  intro v hv
  rw [eq]
  change (_-_) ⬝ᵥ v=0
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct]
  change slope g t*row (reverseMark A (g+t) (reverseStep A g b)) v-
    feedCoefficient g t*row (reverseStep A g (reverseStep A g b)) v=0
  rw [marked v hv,twice v hv,mul_zero,mul_zero,sub_self]

omit [CharZero K] in
theorem ordinary_discrepancy (A : Matrix (Fin s) (Fin s) K) (g : K) :
    discrepancy (hop A g) (shift A g) 1=FrontRead.fourth A g := by
  unfold discrepancy
  rw [first_hop A g]
  rfl

omit [CharZero K] in
theorem signed_discrepancy (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K) :
    discrepancy (reverseStep A g) (rearShift A g) b=RearRead.signedFourth A b g := rfl

end RKResearch.Certified.Graded.DepthEight.Accelerated
