module
public import RKCert.ReviewedNative.RationalBallContraction

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant
open Expr
open scoped Matrix BigOperators

/-- A small end-to-end exact root certificate, including the kernel-reduced
rational inequalities. No derivative theorem or external evaluator. -/
theorem exists_sqrt_two_ball :
    ∃ x : ℝ, |x-(7:ℝ)/5|≤(1:ℝ)/10 ∧ x*x=2 := by
  let F : Fin 1→Expr 1 := fun _=>.add (.mul (.var 0) (.var 0)) (.const (-2))
  let Q : Matrix (Fin 1) (Fin 1) ℚ := !![(5:ℚ)/14]
  let P : Matrix (Fin 1) (Fin 1) ℚ := !![(14:ℚ)/5]
  let c : Fin 1→ℚ := ![(7:ℚ)/5]
  have hinv : P*Q=1 := by decide +kernel
  have hcenter : ∀ i, |eval c (newton F Q i)-c i|≤(1:ℚ)/50 := by decide +kernel
  have hb : ∀ i, (∑ j, ((jet (uniformBox c ((1:ℚ)/10)) (newton F Q i)).slope j).mag)≤(1:ℚ)/10 := by
    decide +kernel
  obtain ⟨x,hx,hF⟩ := exists_root_of_ball F Q P hinv c ((1:ℚ)/10) ((1:ℚ)/10) ((1:ℚ)/50)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hcenter hb
  have h0 := hx 0
  have h1 := congrFun hF 0
  simp [uniformBox,c,Ball.Contains] at h0
  change eval x (F 0)=0 at h1
  simp [F,eval] at h1
  refine ⟨x 0,by simpa [one_div] using h0,?_⟩
  linarith

end RKResearch.Certified.RationalBallSecant
