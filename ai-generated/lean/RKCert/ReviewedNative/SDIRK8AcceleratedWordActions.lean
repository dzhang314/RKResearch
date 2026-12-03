module

public import RKCert.ReviewedNative.GradedShiftedMiddleSlotAdvance
public import RKCert.ReviewedNative.SDIRK8LowAccelerator

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.Accelerated
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Words ShiftedWords ShiftedProbes CubicReads RearRead
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}

def frontMark (g t : K) : List (Letter K) := [.hop g,.mark (g+t)]
def dualMark (g t : K) : List (Letter K) := [.mark (1-g-t),.hop g]
def twiceHop (g : K) : List (Letter K) := [.hop g,.hop g]

theorem front_expansion (A : Matrix (Fin s) (Fin s) K) (g t : K) :
    high A g t=slope g t • run A (frontMark g t) 1-feedCoefficient g t • run A (twiceHop g) 1 := by
  funext i
  change _=slope g t*(act A (.mark (g+t)) (act A (.hop g) 1)) i-
    feedCoefficient g t*(act A (.hop g) (act A (.hop g) 1)) i
  simp only [act_mark,act_hop,fw,pow_one]
  rfl

theorem pull_hop (A : Matrix (Fin s) (Fin s) K) (g : K) (x v : Fin s→K) :
    v ⬝ᵥ act A (.hop g) x=reverseStep A g v ⬝ᵥ x := by
  rw [act_hop,←row_one_is_step]
  exact Matrix.dotProduct_mulVec _ _ _

theorem rear_expansion (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g t : K) (v : Fin s→K) :
    low A b g t ⬝ᵥ v=(-slope g t)*reading A b (dualMark g t) v-
      feedCoefficient g t*reading A b (twiceHop g) v := by
  let M:=reverseStep A g
  have mark : reading A b (dualMark g t) v=codiag (nodes A) (1-g-t) (M b) ⬝ᵥ v:=by
    change b ⬝ᵥ act A (.hop g) (act A (.mark (1-g-t)) v)=_
    rw [pull_hop,act_mark]
    exact move_diag _ _ _ _
  have hop : reading A b (twiceHop g) v=M (M b) ⬝ᵥ v:=by
    change b ⬝ᵥ act A (.hop g) (act A (.hop g) v)=_
    rw [pull_hop,pull_hop]
  have lv : low A b g t=(-slope g t) • codiag (nodes A) (1-g-t) (M b)-
      feedCoefficient g t • M (M b):=by
    funext i
    change slope g t*(M b i*((1-nodes A i)-(g+t)))-feedCoefficient g t*M (M b) i=
      -slope g t*(M b i*(nodes A i-(1-g-t)))-feedCoefficient g t*M (M b) i
    ring
  rw [mark,hop,lv,sub_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

end RKResearch.Certified.Graded.DepthEight.Accelerated
