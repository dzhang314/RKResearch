module

public import RKCert.ReviewedNative.Chronological.RationalAdjustedAffinePair
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

/-! # The exact affine scalar continuation, in one physical row -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Polynomial

variable {K β : Type*} [Field K] [Fintype β] [DecidableEq β]

/-- No primitive-factor division is needed to prove divisibility:
test the cleared identity one step before the affine factor's
root. The nonzero diagonal makes the preceding factor nonzero. -/
theorem scalar_affine_clearing_dvd
    {K : Type*} [Field K] (s Q : K[X]) (y c β τ d : K)
    (c0 : c ≠ 0) (τ0 : τ ≠ 0)
    (cleared :
      C τ * ((X*Q-C β*s).comp (X+1)) * (C y-C c*X) =
        (X+C d)*(C y*Q-C (c*β)*s)*((C y-C c*X).comp (X+1))) :
    C y-C c*X ∣ X*Q-C β*s := by
  let a := y/c
  let D := C y-C c*X
  let N := X*Q-C β*s
  have ca : c*a=y := by dsimp only [a]; field_simp
  have next : (a-1)+1=a := sub_add_cancel a 1
  have prevD : D.eval (a-1)=c := by
    dsimp only [D]
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    rw [mul_sub,ca,mul_one,sub_sub_cancel]
  have atD : D.eval a=0 := by
    dsimp only [D]
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    rw [ca,sub_self]
  have ev := congrArg (fun P : K[X] => P.eval (a-1)) cleared
  change (C τ * N.comp (X+1) * D).eval (a-1) =
    ((X+C d)*(C y*Q-C (c*β)*s)*D.comp (X+1)).eval (a-1) at ev
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one,next,prevD,atD,mul_zero] at ev
  have root : N.eval a = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ev).resolve_right c0)).resolve_left τ0
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr root
  have decompose : D=C (-c)*(X-C a) := by
    rw [mul_sub,← C_mul,neg_mul,ca]
    simp only [D,map_neg,neg_mul,sub_neg_eq_add]
    ring
  refine ⟨(C (-c)⁻¹)*p,?_⟩
  change N=D*(C (-c)⁻¹*p)
  rw [hp,decompose]
  have unit : C (-c)*C (-c)⁻¹ = (1 : K[X]) := by
    rw [← C_mul,mul_inv_cancel₀ (neg_ne_zero.mpr c0),map_one]
  calc
    _ = (C (-c)*C (-c)⁻¹)*((X-C a)*p) := by rw [unit,one_mul]
    _ = _ := by ring

/-- The scalar transfer with numerator `X` continues a polynomial
profile through a new rational row. Both primitive and shifted
reads are needed; divisibility is proved before cancellation at a
root. If both physical coefficients vanish, the shifted primitive
read instead recovers the row directly. -/
theorem rational_scalar_row_continuation
    (G : Matrix β β (RatFunc K)) (unit : IsUnit G)
    (f z : β → RatFunc K) (f₀ : f≠0)
    (s Q : K[X]) (y a δ μ ε : K) (μ₀ : μ≠0) :
    let τ := algebraMap K[X] (RatFunc K)
    let x : RatFunc K := RatFunc.X
    let A := C y-C a*X
    let N := X*Q-C δ*s
    τ (X+C ε) • rationalRowShift G f=(x*RatFunc.C μ) • f →
    τ A • z=τ N • f →
    rationalRowShift G z=x • (a • z+τ Q • f) →
    ∃ p : K[X], z=τ p • f := by
  classical
  intro τ x A N scalar prim shifted
  let σ := parameterShift (1:K)
  let L := X+C ε
  let step (b : K[X]) := b.comp (X+1)
  let S := rationalRowShift G
  have shiftPoly (b : K[X]) : σ (τ b)=τ (step b) := by
    change parameterShift (1:K) (algebraMap K[X] (RatFunc K) b)=_
    rw [parameterShift_polynomial,map_one]
  have hm (b b' : K[X]) : τ (b*b')=τ b*τ b' := map_mul τ b b'
  have ha (b b' : K[X]) : τ (b+b')=τ b+τ b' := map_add τ b b'
  have hs (b b' : K[X]) : τ (b-b')=τ b-τ b' := map_sub τ b b'
  have hC (b : K) : τ (C b)=RatFunc.C b := RatFunc.algebraMap_C _
  have hX : τ (X : K[X])=x := rfl
  obtain ⟨j,j₀⟩ : ∃ j, f j≠0 := by
    by_contra! all
    exact f₀ (funext all)
  by_cases az : A=0
  · have y₀ : y=0 := by
      have at0 := congrArg (fun p : K[X] => p.eval 0) az
      simpa only [A,eval_sub,eval_mul,eval_C,eval_X,mul_zero,sub_zero,eval_zero] using at0
    have a₀ : a=0 := by
      have at1 := congrArg (fun p : K[X] => p.eval 1) az
      have eq : -a=0 := by
        simpa only [A,eval_sub,eval_mul,eval_C,eval_X,mul_one,y₀,zero_sub,eval_zero] using at1
      exact neg_eq_zero.mp eq
    let p : K[X] := C μ⁻¹*((L*Q).comp (X+C (-1)))
    refine ⟨p,?_⟩
    have shiftP : σ (τ p)=RatFunc.C μ⁻¹*(τ L*τ Q) := by
      rw [show p=C μ⁻¹*((L*Q).comp (X+C (-1))) from rfl,hm,hC,map_mul]
      have q : τ ((L*Q).comp (X+C (-1)))=parameterShift (-1:K) (τ (L*Q)) :=
        (parameterShift_polynomial (-1:K) (L*Q)).symm
      rw [q,show σ (RatFunc.C μ⁻¹)=RatFunc.C μ⁻¹ from (parameterShift (1:K)).commutes μ⁻¹,
        show σ (parameterShift (-1:K) (τ (L*Q)))=τ (L*Q) by
          dsimp only [σ]
          rw [parameterShift_add,add_neg_cancel,parameterShift_zero],hm]
    have same : S z=S (τ p • f) := by
      rw [rationalRowShift_smul,shiftP,show S z=x • (a • z+τ Q • f) from shifted,a₀,zero_smul,zero_add]
      have eq : RatFunc.C μ⁻¹*RatFunc.C μ=1 := by rw [← map_mul,inv_mul_cancel₀ μ₀,map_one]
      calc
        _ = x • (τ Q • f) := rfl
        _ = (RatFunc.C μ⁻¹*τ Q) • ((x*RatFunc.C μ) • f) := by
          rw [smul_smul,smul_smul]
          congr 1
          calc
            _ = x*τ Q*(RatFunc.C μ⁻¹*RatFunc.C μ) := by rw [eq,mul_one]
            _ = _ := by ring
        _ = _ := by rw [show (x*RatFunc.C μ) • f=τ L • S f from scalar.symm,smul_smul]; congr 1; ring
    have u := Matrix.vecMul_injective_iff_isUnit.mpr unit
      (show (σ ∘ z) ᵥ* G=(σ ∘ (τ p • f)) ᵥ* G from same)
    funext i
    exact σ.injective (congrFun u i)
  · have zsh : τ (step A) • S z=τ (step N) • S f := by
      have e := congrArg S prim
      change rationalRowShift G (τ A • z)=rationalRowShift G (τ N • f) at e
      rw [rationalRowShift_smul,rationalRowShift_smul] at e
      change σ (τ A) • S z=σ (τ N) • S f at e
      rwa [shiftPoly,shiftPoly] at e
    have e1 : τ A*z j=τ N*f j := congrFun prim j
    have e2 : S z j=x*(RatFunc.C a*z j+τ Q*f j) := by
      have q := congrFun shifted j
      change S z j=x*(a • z j+τ Q*f j) at q
      rwa [RatFunc.smul_eq_C_mul] at q
    have e3 : τ L*S f j=(x*RatFunc.C μ)*f j := congrFun scalar j
    have e4 : τ (step A)*S z j=τ (step N)*S f j := congrFun zsh j
    have elim : RatFunc.C a*τ N+τ A*τ Q=τ (C y*Q-C (a*δ)*s) := by
      dsimp only [A,N]
      simp only [hs,hm,hC,hX,map_mul]
      ring
    have cleared : C μ*step N*A=L*(C y*Q-C (a*δ)*s)*step A := by
      apply (FaithfulSMul.algebraMap_injective K[X] (RatFunc K))
      rw [hm,hm,hm,hm,hC,← elim]
      apply mul_left_cancel₀ (mul_ne_zero RatFunc.X_ne_zero j₀)
      calc
        _ = τ A*τ (step N)*((x*RatFunc.C μ)*f j) := by ring
        _ = τ A*τ L*(τ (step N)*S f j) := by rw [← e3]; ring
        _ = τ A*τ L*(τ (step A)*S z j) := by rw [← e4]
        _ = x*τ L*τ (step A)*(RatFunc.C a*(τ A*z j)+τ A*τ Q*f j) := by rw [e2]; ring
        _ = _ := by rw [e1]; ring
    have div : A∣N := by
      by_cases a₀ : a=0
      · have y₀ : y≠0 := by intro eq; apply az; simp [A,a₀,eq]
        have eqA : A=C y := by simp [A,a₀]
        refine ⟨C y⁻¹*N,?_⟩
        rw [eqA,← mul_assoc,← map_mul,mul_inv_cancel₀ y₀,map_one,one_mul]
      · exact scalar_affine_clearing_dvd s Q y a δ μ ε a₀ μ₀ cleared
    obtain ⟨p,hp⟩ := div
    refine ⟨p,?_⟩
    apply (smul_right_injective _ (RatFunc.algebraMap_ne_zero az))
    change τ A • z=τ A • (τ p • f)
    rw [prim,hp,hm,smul_smul]

end RKResearch.Certified.Graded.Chronological
