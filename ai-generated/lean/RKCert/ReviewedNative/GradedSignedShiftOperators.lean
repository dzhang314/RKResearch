module

public import RKCert.ReviewedNative.GradedActualSignedWords

@[expose] public section
/-! Reverse integration and reflected clock multiplication on the
unnormalized original row. Shifts are costed in the original word bank. -/
namespace RKResearch.Certified.Graded.RearRead
open scoped Matrix
variable {I K : Type*} [Fintype I] [Field K]

def reverseStep (A : Matrix I I K) (g : K) : (I→K)→ₗ[K](I→K) :=
  mat Aᵀ - g • LinearMap.id

def reverseMark (A : Matrix I I K) (g : K) : (I→K)→ₗ[K](I→K) :=
  diag (fun i=>1-g-nodes A i)

theorem step_at (A : Matrix I I K) (g : K) (x : I→K) (i : I) :
    reverseStep A g x i=(x ᵥ* A) i-g*x i := by
  change (Aᵀ *ᵥ x) i-g*x i=_
  rw [Matrix.mulVec_transpose]

theorem mark_at (A : Matrix I I K) (g : K) (x : I→K) (i : I) :
    reverseMark A g x i=(1-g-nodes A i)*x i := rfl

theorem adj_hop (A : Matrix I I K) (g : K) (x : I→K) :
    adjAct A (.hop g) x=reverseStep A g x := by
  funext i
  exact (step_at A g x i).symm

theorem adj_mark_shift (A : Matrix I I K) (g : K) (x : I→K) :
    adjAct A (.mark (1-g)) x= -reverseMark A g x := by
  funext i
  change nodes A i*x i-(1-g)*x i=-((1-g-nodes A i)*x i)
  ring

theorem adj_mark_one (A : Matrix I I K) (x : I→K) :
    adjAct A (.mark 1) x= -reverseMark A 0 x := by
  simpa only [sub_zero] using adj_mark_shift A 0 x

theorem silent_mono (A : Matrix I I K) {j k : ℕ} (le : j≤k) : silentRows A k≤silentRows A j :=
  fun _ h=>mem_silent.mpr (fun x hx=>(mem_silent.mp h) x (treeSpace_mono A le hx))

end RKResearch.Certified.Graded.RearRead
