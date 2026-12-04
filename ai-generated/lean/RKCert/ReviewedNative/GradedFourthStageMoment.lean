module

public import RKCert.ReviewedNative.GradedFifthStageReads
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace RKResearch.Certified.Graded.CausalFour
variable {I K : Type*} [Fintype I] [Field K] {M : (I→K)→ₗ[K](I→K)} {p : Fin 10→I}

theorem Chain.fourth_moment (T : Chain M p) (z h : I→K) {t : K}
    (live : ∀j,z (firstFive p j)≠0) (seed : M z=h*z)
    (h₀ : h (p 0)=0) (h₁ : h (p 1)=t) (h₂ : h (p 2)=2*t) :
    sampleFive p z (M (M z)) 3=t*T.prefixMatrix z 3 1+2*t*T.prefixMatrix z 3 2:=by
  let S:=sampleFive p z
  let N:=T.prefixMatrix z
  have e:=congrFun (T.normalized_step z live (M z)) 3
  change S (M (M z)) 3=∑j:Fin 5,N 3 j*S (M z) j at e
  rw [Fin.sum_univ_five] at e
  have c (j : Fin 5) : S (M z) j=h (firstFive p j):=by
    rw [seed]
    exact mul_div_cancel_right₀ _ (live j)
  have no₃ : N 3 3=0:=T.prefix_dead z (by decide)
  have no₄ : N 3 4=0:=T.prefix_dead z (by decide)
  rw [no₃,no₄,c 0,c 1,c 2] at e
  change S (M (M z)) 3=N 3 0*h (p 0)+N 3 1*h (p 1)+N 3 2*h (p 2)+0*S (M z) 3+0*S (M z) 4 at e
  rw [h₀,h₁,h₂] at e
  change S (M (M z)) 3=t*N 3 1+2*t*N 3 2
  linear_combination e

end RKResearch.Certified.Graded.CausalFour
