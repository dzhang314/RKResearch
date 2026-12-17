module

public import RKCert.ReviewedNative.CausalPureFaceCut
public import RKCert.ReviewedNative.GradedSylvesterEvaluationRows

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Fraction-free scalar exit for two simultaneous pure faces

The exact sealed scalar enclosure can supply a padded determinant guard.
No order of the numerical clocks or nonzero pooled mass is used here.
-/

namespace RKResearch.Certified.CausalPureFace.Scalar

open Polynomial
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K]

/-- A determinant guard excludes common finite roots of the padded
degree-at-most tests, even if one or both actual degrees drop. -/
theorem no_common_root_of_padded_det {P Q : K[X]} {m n : ℕ} (pos : 0<m+n)
    (dP : P.natDegree≤m) (dQ : Q.natDegree≤n)
    (det : (Polynomial.sylvester P Q m n).det≠0) {r : K}
    (p : P.eval r=0) (q : Q.eval r=0) : False := by
  let v : Fin (m+n) → K := fun i => r^i.val
  have eq : v ᵥ* Polynomial.sylvester P Q m n=0 := by
    funext j
    exact PaddedProjection.evaluation_kills dP dQ p q j
  have unit : IsUnit (Polynomial.sylvester P Q m n) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det)
  have vz : v=0 := Matrix.vecMul_injective_iff_isUnit.mpr unit (eq.trans (Matrix.zero_vecMul _).symm)
  have z := congrFun vz ⟨0,pos⟩
  simp [v] at z


/-- Five reads from the common weighted linear functional. -/
structure FaceScalars (K : Type*) where
  a₀ : K
  a₁ : K
  a₂ : K
  c₀ : K
  c₁ : K

namespace FaceScalars

def delta (v : FaceScalars K) : K := v.a₀*v.c₁-v.a₁*v.c₀

def h (v : FaceScalars K) (r : K) : K := v.c₀-r*v.a₀

def t (v : FaceScalars K) (r : K) : K := v.c₁-r*v.a₁

def e (v : FaceScalars K) (r : K) : K := v.t r*v.a₁-v.h r*v.a₂

theorem a₀t_sub_a₁h (v : FaceScalars K) (r : K) :
    v.a₀*v.t r-v.a₁*v.h r=v.delta := by
  unfold t h delta
  ring

/-- The simultaneous faces pay the affine relation without dividing by
a mass or pivot. The nonzero delta guard additionally gives the usual
rational reconstruction condition on H. -/
theorem clear (v : FaceScalars K) {r s t : K}
    (first : v.a₂-(s+t)*v.a₁+s*t*v.a₀=0) (second : v.h r*t=v.t r) :
    v.delta*s=v.e r := by
  rw [← v.a₀t_sub_a₁h r, e, ← second]
  calc
    (v.a₀*(v.h r*t)-v.a₁*v.h r)*s =
        v.h r*(t*v.a₁-v.a₂) + v.h r*(v.a₂-(s+t)*v.a₁+s*t*v.a₀) := by ring
    _ = v.h r*t*v.a₁-v.h r*v.a₂ := by rw [first,mul_zero,add_zero]; ring

theorem h_ne_zero (v : FaceScalars K) {r t : K}
    (second : v.h r*t=v.t r) (delta : v.delta≠0) : v.h r≠0 := by
  intro zero
  apply delta
  rw [← v.a₀t_sub_a₁h r,← second,zero,zero_mul,mul_zero,mul_zero,sub_zero]

def clearedHull (v : FaceScalars K) (F : K[X]) (r : K) : K[X] :=
  F*(X-C r)*(C v.delta*X-C (v.e r))*(C (v.h r)*X-C (v.t r))

/-- Both scalar moments of the cleared hull follow from those of the
true hull even if H or delta happen to vanish. -/
theorem clearedHull_eq (v : FaceScalars K) (F : K[X]) {r s t : K}
    (first : v.a₂-(s+t)*v.a₁+s*t*v.a₀=0) (second : v.h r*t=v.t r) :
    v.clearedHull F r = (v.delta*v.h r) • (F*(X-C r)*(X-C s)*(X-C t)) := by
  have fs : C v.delta*X-C (v.e r)=C v.delta*(X-C s) := by
    rw [← v.clear first second,map_mul]
    ring
  have ft : C (v.h r)*X-C (v.t r)=C (v.h r)*(X-C t) := by
    rw [← second,map_mul]
    ring
  rw [clearedHull,fs,ft,Polynomial.smul_eq_C_mul,map_mul]
  ring

end FaceScalars

/-- The read of three affine-in-r factors is one cubic at most.
Both actual hull tests use this same coefficient construction. -/
def affineTripleRead (L : K[X] →ₗ[K] K) (a₀ a₁ b₀ b₁ c₀ c₁ : K[X]) : K[X] :=
  monomial 0 (L (a₀*b₀*c₀)) +
  monomial 1 (L (a₁*b₀*c₀+a₀*b₁*c₀+a₀*b₀*c₁)) +
  monomial 2 (L (a₁*b₁*c₀+a₁*b₀*c₁+a₀*b₁*c₁)) +
  monomial 3 (L (a₁*b₁*c₁))

theorem affineTripleRead_degree (L : K[X] →ₗ[K] K) (a₀ a₁ b₀ b₁ c₀ c₁ : K[X]) :
    (affineTripleRead L a₀ a₁ b₀ b₁ c₀ c₁).natDegree≤3 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have z₀ : i≠0 := by omega
  have z₁ : (1 : ℕ)≠i := by omega
  have z₂ : (2 : ℕ)≠i := by omega
  have z₃ : (3 : ℕ)≠i := by omega
  simp [affineTripleRead,coeff_monomial,coeff_C,z₀,z₁,z₂,z₃]

theorem affineTripleRead_eval (L : K[X] →ₗ[K] K) (a₀ a₁ b₀ b₁ c₀ c₁ : K[X]) (r : K) :
    (affineTripleRead L a₀ a₁ b₀ b₁ c₀ c₁).eval r =
      L ((a₀+r • a₁)*(b₀+r • b₁)*(c₀+r • c₁)) := by
  have expand : (a₀+r • a₁)*(b₀+r • b₁)*(c₀+r • c₁) =
      a₀*b₀*c₀ + r • (a₁*b₀*c₀+a₀*b₁*c₀+a₀*b₀*c₁) +
      r^2 • (a₁*b₁*c₀+a₁*b₀*c₁+a₀*b₁*c₁) + r^3 • (a₁*b₁*c₁) := by
    simp only [Polynomial.smul_eq_C_mul,map_pow]
    ring
  rw [expand]
  simp only [affineTripleRead,eval_add,eval_monomial,map_add,map_smul,smul_eq_mul]
  ring

namespace FaceScalars

/-- The padded scalar moment in the unknown chronological first label. -/
def scalarTest (v : FaceScalars K) (M : K[X] →ₗ[K] K) (F : K[X]) (j : ℕ) : K[X] :=
  affineTripleRead (M.comp (LinearMap.mulLeft K (X^j*F)))
    X (-1)
    (C v.delta*X-C (v.a₁*v.c₁-v.a₂*v.c₀)) (C (v.a₁^2-v.a₂*v.a₀))
    (C v.c₀*X-C v.c₁) (C v.a₁-C v.a₀*X)

theorem scalarTest_degree (v : FaceScalars K) (M : K[X] →ₗ[K] K) (F : K[X]) (j : ℕ) :
    (v.scalarTest M F j).natDegree≤3 :=
  affineTripleRead_degree _ _ _ _ _ _ _

theorem scalarTest_eval (v : FaceScalars K) (M : K[X] →ₗ[K] K) (F : K[X]) (j : ℕ) (r : K) :
    (v.scalarTest M F j).eval r=M (X^j*v.clearedHull F r) := by
  rw [scalarTest,affineTripleRead_eval,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  congr 1
  simp only [clearedHull,e,h,t,Polynomial.smul_eq_C_mul,map_sub,map_mul,map_pow]
  ring

/-- Conditional exact scalar exit: both actual pure faces and both true
hull moments contradict the one padded determinant guard. -/
theorem no_frame_of_padded_det (v : FaceScalars K) (M : K[X] →ₗ[K] K) (F : K[X])
    {r s t : K} (first : v.a₂-(s+t)*v.a₁+s*t*v.a₀=0) (second : v.h r*t=v.t r)
    (plain : M (F*(X-C r)*(X-C s)*(X-C t))=0)
    (marked : M (X*(F*(X-C r)*(X-C s)*(X-C t)))=0)
    (det : (Polynomial.sylvester (v.scalarTest M F 0) (v.scalarTest M F 1) 3 3).det≠0) :
    False := by
  apply no_common_root_of_padded_det (by decide)
    (v.scalarTest_degree M F 0) (v.scalarTest_degree M F 1) det (r:=r)
  · rw [v.scalarTest_eval,v.clearedHull_eq F first second,pow_zero,one_mul,map_smul,plain,smul_zero]
  · rw [v.scalarTest_eval,v.clearedHull_eq F first second,pow_one,mul_smul_comm,map_smul,marked,smul_zero]

section PaidModel

variable [CharZero K]

/-- Actual scalar moment names for the two primitive faces. -/
def ofProbe (M : K[X] →ₗ[K] K) (F : K[X]) : FaceScalars K :=
  ⟨M ((X-1)*primitiveMinusId F),
    M ((X-1)*X*primitiveMinusId F),
    M ((X-1)*X^2*primitiveMinusId F),
    M ((X-1)*primitiveMinusId (X*F)),
    M ((X-1)*X*primitiveMinusId (X*F))⟩

/-- Recover the replay's two elementary scalar identities from the
actual marked polynomial faces, without choosing pivot quotients. -/
theorem ofProbe_faces (M : K[X] →ₗ[K] K) (F : K[X]) {r s t : K}
    (first : M ((X-1)*(X-C s)*(X-C t)*primitiveMinusId F)=0)
    (second : M ((X-1)*(X-C t)*primitiveMinusId ((X-C r)*F))=0) :
    let v := ofProbe M F
    v.a₂-(s+t)*v.a₁+s*t*v.a₀=0 ∧ v.h r*t=v.t r := by
  have f : (X-1)*(X-C s)*(X-C t)*primitiveMinusId F =
      (X-1)*X^2*primitiveMinusId F-(s+t) • ((X-1)*X*primitiveMinusId F) +
      (s*t) • ((X-1)*primitiveMinusId F) := by
    simp only [Polynomial.smul_eq_C_mul,map_add,map_mul]
    ring
  have j : primitiveMinusId ((X-C r)*F) =
      primitiveMinusId (X*F)-r • primitiveMinusId F := by
    rw [show (X-C r)*F=X*F-r • F by simp [sub_mul,Polynomial.smul_eq_C_mul],map_sub,map_smul]
  have g : (X-1)*(X-C t)*primitiveMinusId ((X-C r)*F) =
      ((X-1)*X*primitiveMinusId (X*F)-r • ((X-1)*X*primitiveMinusId F)) -
      t • ((X-1)*primitiveMinusId (X*F)-r • ((X-1)*primitiveMinusId F)) := by
    rw [j]
    simp only [Polynomial.smul_eq_C_mul]
    ring
  rw [f] at first
  rw [g] at second
  dsimp only [ofProbe,FaceScalars.h,FaceScalars.t]
  refine ⟨by simpa only [map_add,map_sub,map_smul,smul_eq_mul] using first,?_⟩
  have h := sub_eq_zero.mp (by simpa only [map_sub,map_smul,smul_eq_mul] using second :
      M ((X-1)*X*primitiveMinusId (X*F))-r*M ((X-1)*X*primitiveMinusId F)-
        t*(M ((X-1)*primitiveMinusId (X*F))-r*M ((X-1)*primitiveMinusId F))=0)
  rw [mul_comm]
  exact h.symm

/-- The mono-repeat scalar consumer, with the two actual model faces
and the sealed scalar guard supplied independently. -/
theorem no_frame_of_probe_faces (M : K[X] →ₗ[K] K) (F : K[X]) {r s t : K}
    (first : M ((X-1)*(X-C s)*(X-C t)*primitiveMinusId F)=0)
    (second : M ((X-1)*(X-C t)*primitiveMinusId ((X-C r)*F))=0)
    (plain : M (F*(X-C r)*(X-C s)*(X-C t))=0)
    (marked : M (X*(F*(X-C r)*(X-C s)*(X-C t)))=0)
    (det : (Polynomial.sylvester ((ofProbe M F).scalarTest M F 0)
      ((ofProbe M F).scalarTest M F 1) 3 3).det≠0) : False := by
  have faces := ofProbe_faces M F first second
  exact (ofProbe M F).no_frame_of_padded_det M F faces.1 faces.2 plain marked det

end PaidModel

end FaceScalars

end

end RKResearch.Certified.CausalPureFace.Scalar
