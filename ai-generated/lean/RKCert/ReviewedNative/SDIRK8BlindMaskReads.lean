module

public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.SDIRK8SignedShiftedCubic
import Mathlib.Tactic.Ring

@[expose] public section
/-! The two original signed quadratic tests used by the undetected
branch.  They are paid against literal ordinary trees of grades four
and five; no reflected tableau or division by an output is involved. -/
namespace RKResearch.Certified.Graded.BlindMask
open FiniteRootedTree RearRead
variable {I K : Type*} [Fintype I] [Field K]

def head (A : Matrix I I K) (g : K) (i : I) := (nodes A i-g)/g
def rear (A : Matrix I I K) (g : K) (i : I) := (1-g-nodes A i)/g

def mask (A : Matrix I I K) (g x z : K) (i : I) : K :=
  let h:=head A g i
  (h^2-2*h-1)*(h-x)*(h-z)

private theorem ones (A : Matrix I I K) (k : ℕ) : (1 : I→K)∈treeSpace A k := by
  have h:=Φ_mem_treeSpace A .leaf (j:=k) (by simp)
  simpa using h

private theorem affine (A : Matrix I I K) (a d : K) :
    (fun i=>a*nodes A i+d)∈treeSpace A 1 := by
  have nc : nodes A∈treeSpace A 1 := mat_treeSpace A 0 (ones A 0)
  have v:=(treeSpace A 1).add_mem ((treeSpace A 1).smul_mem a nc)
    ((treeSpace A 1).smul_mem d (ones A 1))
  have eq : (fun i=>a*nodes A i+d)=a • nodes A + d • (1:I→K):=by
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact eq ▸ v

theorem head_mem (A : Matrix I I K) (g : K) : head A g∈treeSpace A 1 := by
  have eq : head A g=fun i=>g⁻¹*nodes A i+(-g)*g⁻¹:=by
    funext i
    unfold head
    rw [div_eq_mul_inv]
    ring
  rw [eq]
  exact affine A _ _

theorem rear_mem (A : Matrix I I K) (g : K) : rear A g∈treeSpace A 1 := by
  have eq : rear A g=fun i=>(-g⁻¹)*nodes A i+(1-g)*g⁻¹:=by
    funext i
    unfold rear
    rw [div_eq_mul_inv]
    ring
  rw [eq]
  exact affine A _ _

theorem mask_mem (A : Matrix I I K) (g x z : K) : mask A g x z∈treeSpace A 4 := by
  let h:=head A g
  have h1 : h∈treeSpace A 1:=head_mem A g
  have q : h*h-(2:K) • h-1∈treeSpace A 2:=
    (treeSpace A 2).sub_mem ((treeSpace A 2).sub_mem (treeSpace_mul (A:=A) (m:=1) (n:=1) h1 h1)
      ((treeSpace A 2).smul_mem 2 (treeSpace_mono A (by decide : 1≤2) h1))) (ones A 2)
  have lin (a:K) : h-a • (1:I→K)∈treeSpace A 1:=
    (treeSpace A 1).sub_mem h1 ((treeSpace A 1).smul_mem a (ones A 1))
  have eq : mask A g x z=(h*h-(2:K) • h-1)*(h-x • (1:I→K))*(h-z • (1:I→K)):=by
    funext i
    simp only [mask,h,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,pow_two]
  rw [eq]
  have h3:=treeSpace_mul (A:=A) (m:=2) (n:=1) q (lin x)
  exact treeSpace_mul (A:=A) (m:=3) (n:=1) h3 (lin z)

/-- Both tests are against the actual signed quadratic row.  Even
`g=0` is harmless for this membership-only identity. -/
theorem signed_reads [CharZero K] {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b) (g x z : K) :
    row (signedSecond A b) (mask A g x z)=0 ∧
    row (signedSecond A b) (rear A g * mask A g x z)=0 := by
  have e : signedSecond A b∈silentRows A 5:=by
    rw [←second_combo]
    exact (term_membership o).2.1
  exact ⟨mem_silent.mp e _ (treeSpace_mono A (by decide : 4≤5) (mask_mem A g x z)),
    mem_silent.mp e _ (treeSpace_mul (A:=A) (m:=1) (n:=4) (rear_mem A g) (mask_mem A g x z))⟩

end RKResearch.Certified.Graded.BlindMask
