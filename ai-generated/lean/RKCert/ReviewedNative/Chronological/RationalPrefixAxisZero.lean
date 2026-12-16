module

public import RKCert.ReviewedNative.Chronological.RationalPrefixRank
public import RKCert.ReviewedNative.Chronological.RationalTransferGauge

public section

/-! # A new physical axis cannot appear while its error read is detected -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

/-- A pencil transfer wholly supported on a constant axis is zero
if the axis is not a constant error. This uses the exact affine
pencil and the same invertible shift matrix, not a growth estimate. -/
theorem rationalTransfer_axis_zero_of_detected
    {K I κ β : Type*} [Field K] [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype β] [DecidableEq β]
    (T D Q : Matrix κ I K) (U : Matrix I β (RatFunc K)) (G : Matrix β β (RatFunc K))
    (p : I) (unit : IsUnit G)
    (detect : Q.mulVecLin (Pi.single p 1)≠0)
    (support : ∀ i, i≠p → ∀ j, U i j=0)
    (pen : ∀ j, (fun i => U i j)∈rationalPencilKernel T D 0)
    (tr : Q.map (algebraMap K (RatFunc K))*U.map (parameterShift (1:K))*G=
      T.map (algebraMap K (RatFunc K))*U) :
    U=0 := by
  classical
  let τ := algebraMap K (RatFunc K)
  let σ := parameterShift (1:K)
  let w : I → K := Pi.single p 1
  let u := τ ∘ w
  have col (j : β) : (fun i => U i j)=U p j • u := by
    funext i
    by_cases hi : i=p
    · subst i
      change U p j=U p j*τ ((Pi.single p (1:K) : I → K) p)
      rw [Pi.single_eq_same,map_one,mul_one]
    · change U i j=U p j*τ ((Pi.single p (1:K) : I → K) i)
      rw [support i hi j,Pi.single_eq_of_ne hi,map_zero,mul_zero]
  have clock : T.map τ*U=0 := by
    ext i j
    have pcol := pen j
    rw [col] at pcol
    have killed : rationalRead T (U p j • u)=0 := by
      by_cases h : U p j=0
      · rw [h,zero_smul,map_zero]
      · have k := (rationalPencilKernel T D 0).smul_mem (U p j)⁻¹ pcol
        rw [smul_smul,inv_mul_cancel₀ h,one_smul] at k
        rw [map_smul,rationalPencil_constant_clock_zero T D 0 w k,smul_zero]
    change rationalRead T (fun k => U k j) i=0
    rw [col,killed,Pi.zero_apply]
  have oq : Q.map τ*U.map σ=0 := by
    have eq := tr
    change Q.map τ*U.map σ*G=T.map τ*U at eq
    rw [clock] at eq
    have det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp unit
    have out := congrArg (fun A : Matrix κ β (RatFunc K) => A*G⁻¹) eq
    rwa [Matrix.mul_nonsing_inv_cancel_right G _ det,Matrix.zero_mul] at out
  have uobs : rationalRead Q u≠0 := by
    intro zero
    apply detect
    funext i
    have z := congrFun zero i
    have q := RingHom.map_mulVec τ Q w i
    change τ (Q.mulVecLin w i)=rationalRead Q u i at q
    apply τ.injective
    change τ (Q.mulVecLin w i)=τ 0
    change rationalRead Q u i=0 at z
    exact (q.trans z).trans (map_zero τ).symm
  have shiftAxis (i : I) : σ (u i)=u i := (parameterShift (1:K)).commutes (w i)
  have step (j : β) : rationalRead Q (σ (U p j) • u)=0 := by
    have eq : (fun i => U.map σ i j)=σ (U p j) • u := by
      funext i
      change σ (U i j)=σ (U p j)*u i
      have input : U i j=U p j*u i := congrFun (col j) i
      rw [input,map_mul,shiftAxis]
    rw [← eq]
    funext i
    exact congrArg (fun M : Matrix κ β (RatFunc K) => M i j) oq
  ext i j
  have val : U p j=0 := by
    by_contra hn
    have nz : σ (U p j)≠0 := fun eq => hn (σ.injective (eq.trans (map_zero σ).symm))
    apply uobs
    have q := step j
    rw [map_smul] at q
    exact (smul_eq_zero.mp q).resolve_left nz
  by_cases h : i=p
  · simpa only [h,Matrix.zero_apply] using val
  · exact support i h j

end RKResearch.Certified.Graded.Chronological
