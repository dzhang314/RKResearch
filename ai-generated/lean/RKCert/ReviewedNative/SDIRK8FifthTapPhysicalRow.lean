module

public import RKCert.ReviewedNative.GradedFifthStageReads
public import RKCert.ReviewedNative.SDIRK8FifthTapSolvedRow
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Exact row identification from the original signed or ordinary operator.
The nonzero original fifth-site head derivative yields a nonzero fourth-site
head as a consequence; this denominator is not imposed separately. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
open CausalFour
variable {I K : Type*} [Fintype I] [Field K] [CharZero K] {p : Fin 10→I} {M : (I→K)→ₗ[K](I→K)}

theorem normalized_fifth_row (T : Chain M p) {t : K} (nt : t≠0) (z h B : I→K)
    (live : ∀j,z (firstFive p j)≠0) (seed : M z=h*z)
    (h₀ : h (p 0)=0) (h₁ : h (p 1)=t) (h₂ : h (p 2)=2*t)
    (e₀ : B (p 0)=0) (e₁ : B (p 1)=0) (e₂ : B (p 2)=0) (step : M B (p 4)≠0) :
    let S:=sampleFive p z
    let N:=T.prefixMatrix z
    S B 3≠0 ∧ ![N 4 0,N 4 1,N 4 2,N 4 3]=
      solvedRow t (h (p 3)) (h (p 4)) (S (M (M z)) 4) (S (M (h*(h*z))) 4) (S B 3) (S (M B) 4):=by
  let S:=sampleFive p z
  let N:=T.prefixMatrix z
  change S B 3≠0 ∧ ![N 4 0,N 4 1,N 4 2,N 4 3]=_
  have read (v : I→K) : S (M v) 4=N 4 0*S v 0+N 4 1*S v 1+N 4 2*S v 2+N 4 3*S v 3:=
    T.fifth_sample z live v
  have one (j : Fin 5) : S z j=1:=congrFun (normalized_seed z live) j
  have hh (j : Fin 5) : S (h*z) j=h (firstFive p j):=mul_div_cancel_right₀ _ (live j)
  have mm (j : Fin 5) : S (M z) j=h (firstFive p j):=by rw [seed];exact hh j
  have sq (j : Fin 5) : S (h*(h*z)) j=h (firstFive p j)^2:=by
    change (h (firstFive p j)*(h (firstFive p j)*z (firstFive p j)))/z (firstFive p j)=_
    rw [←mul_assoc,mul_div_cancel_right₀ _ (live j),pow_two]
  have zero (j : Fin 5) (d : B (firstFive p j)=0) : S B j=0:=by
    change B (firstFive p j)/z (firstFive p j)=0
    rw [d,zero_div]
  have marked:=read B
  rw [zero 0 e₀,zero 1 e₁,zero 2 e₂] at marked
  simp only [mul_zero,zero_add] at marked
  have nstep : S (M B) 4≠0:=div_ne_zero step (live 4)
  have nH : S B 3≠0:=fun lost=>nstep (by rw [marked,lost,mul_zero])
  refine ⟨nH,four_taps nt nH ?_ ?_ ?_ marked.symm⟩
  · have e:=read z
    simp only [mm,one,mul_one] at e
    exact e.symm
  · have e:=read (M z)
    rw [mm 0,mm 1,mm 2,mm 3] at e
    change S (M (M z)) 4=N 4 0*h (p 0)+N 4 1*h (p 1)+N 4 2*h (p 2)+N 4 3*h (p 3) at e
    rw [h₀,h₁,h₂] at e
    linear_combination -e
  · have e:=read (h*(h*z))
    rw [sq 0,sq 1,sq 2,sq 3] at e
    change S (M (h*(h*z))) 4=N 4 0*h (p 0)^2+N 4 1*h (p 1)^2+N 4 2*h (p 2)^2+N 4 3*h (p 3)^2 at e
    rw [h₀,h₁,h₂] at e
    linear_combination -e

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
