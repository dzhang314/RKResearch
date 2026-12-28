module
public import RKCert.ReviewedNative.Chronological.RankOnlyAnnihilator
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Polynomial.Div

public section
namespace RKResearch.Certified.Graded.Chronological
open Module Polynomial Matrix
open scoped Classical
noncomputable section
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- Membership bookkeeping for operators advancing a grade by one. -/
theorem filtered_pow_mem (D : ℕ → Submodule K E) (B : End K E)
    (hB : ∀ a z,z∈D a → B z∈D (a+1)) (a k : ℕ) (z : E) (hz : z∈D a) :
    (B^k) z∈D (a+k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact hB (a+k) _ ih

theorem filtered_aeval_mem (D : ℕ → Submodule K E) (B : End K E)
    (hD : Monotone D) (hB : ∀ a z,z∈D a → B z∈D (a+1))
    (p : K[X]) (a m : ℕ) (hm : p.natDegree≤m) (z : E) (hz : z∈D a) :
    aeval B p z∈D (a+m) := by
  rw [Polynomial.aeval_endomorphism,Polynomial.sum_def]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  exact hD (by have := le_natDegree_of_mem_supp k hk; omega)
    (filtered_pow_mem D B hB a k z hz)

theorem invariant_aeval_mem (V : Submodule K E) (B : End K E)
    (hB : ∀ z∈V,B z∈V) (p : K[X]) (z : E) (hz : z∈V) :
    aeval B p z∈V := by
  rw [Polynomial.aeval_endomorphism,Polynomial.sum_def]
  apply Submodule.sum_mem
  intro k _
  exact V.smul_mem _ (invariant_pow_mem B V hB k z hz)

/-- A noninvariant compression may leak into grade r at each step.
The accumulated error after k primitive applications is in grade r+k. -/
theorem compressed_power_defect (D : ℕ → Submodule K E) (B : End K E) (b : End K F)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E)
    (hD : Monotone D) (hB : ∀ a z,z∈D a → B z∈D (a+1))
    (r : ℕ) (hι : ∀ y,B (ι y)-ι (b y)∈D r)
    (z : E) (hz : z-ι (π z)∈D r) (k : ℕ) :
    (B^k) z-ι ((b^k) (π z))∈D (r+k) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    have h := hB _ _ ih
    have hi := hD (show r≤r+k+1 by omega) (hι ((b^k) (π z)))
    have he := (D (r+k+1)).add_mem h hi
    convert he using 1 <;> simp only [map_sub] <;> abel

/-- Lifting a polynomial of degree at most m only costs m grade
steps, even if the compression is not an invariant quotient. -/
theorem compressed_aeval_defect (D : ℕ → Submodule K E) (B : End K E) (b : End K F)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E)
    (hD : Monotone D) (hB : ∀ a z,z∈D a → B z∈D (a+1))
    (r : ℕ) (hι : ∀ y,B (ι y)-ι (b y)∈D r)
    (z : E) (hz : z-ι (π z)∈D r) (p : K[X]) (m : ℕ) (hm : p.natDegree≤m) :
    aeval B p z-ι (aeval b p (π z))∈D (r+m) := by
  rw [Polynomial.aeval_endomorphism,Polynomial.aeval_endomorphism,Polynomial.sum_def,Polynomial.sum_def,
    map_sum,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro k hk
  rw [map_smul,← smul_sub]
  exact (D (r+m)).smul_mem _ (hD (by have := le_natDegree_of_mem_supp k hk; omega)
    (compressed_power_defect D B b π ι hD hB r hι z hz k))

/-- The bounded-degree annihilator of the compressed primitive
lifts to the error filtration. -/
theorem compressed_annihilator_lift (D : ℕ → Submodule K E) (B : End K E) (b : End K F)
    (π : E →ₗ[K] F) (ι : F →ₗ[K] E)
    (hD : Monotone D) (hB : ∀ a z,z∈D a → B z∈D (a+1))
    (r : ℕ) (hι : ∀ y,B (ι y)-ι (b y)∈D r)
    (V : Submodule K E) (hV : ∀ z∈V,z-ι (π z)∈D r)
    (p : K[X]) (m : ℕ) (hm : p.natDegree≤m) (hp : aeval b p=0) :
    ∀ z∈V,aeval B p z∈D (r+m) := by
  intro z hz
  have h := compressed_aeval_defect D B b π ι hD hB r hι z (hV z hz) p m hm
  rw [hp,LinearMap.zero_apply,map_zero,sub_zero] at h
  exact h

/-- Polynomial division handles arbitrarily long primitive runs,
without increasing the grade allowance. -/
theorem annihilator_power_reduction
    (D : ℕ→Submodule K E) (B : End K E) (hD : Monotone D)
    (hB : ∀ a z,z∈D a→B z∈D (a+1))
    (V : Submodule K E) (hV : ∀ z∈V,B z∈V)
    (r m : ℕ) (p : K[X]) (hp : p.Monic) (hm : p.natDegree≤m)
    (hkill : ∀ z∈V,aeval B p z∈D (r+m))
    (z : E) (hz : z∈V) (hDz : z∈D (r+2)) (k : ℕ) :
    (B^k) z∈D (r+m+1) := by
  by_cases h1 : p=1
  · subst p
    have h := hkill ((B^k) z) (invariant_pow_mem B V hV k z hz)
    rw [map_one] at h
    exact hD (by omega) h
  · let q := Polynomial.divByMonic (X^k : K[X]) p
    let u := Polynomial.modByMonic (X^k : K[X]) p
    have hu : u.natDegree<p.natDegree := natDegree_modByMonic_lt _ hp h1
    have hu' := filtered_aeval_mem D B hD hB u (r+2) (m-1) (by omega) z hDz
    have huv : aeval B u z∈D (r+m+1) := hD (by omega) hu'
    have hq : aeval B q z∈V := invariant_aeval_mem V B hV q z hz
    have hpq : aeval B p (aeval B q z)∈D (r+m+1) :=
      hD (by omega) (hkill _ hq)
    have he : u+p*q=X^k := modByMonic_add_div _ _
    have h := congrArg (fun f : K[X]=>aeval B f z) he
    rw [map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,map_pow,aeval_X] at h
    rw [← h]
    exact (D _).add_mem huv hpq



theorem ordered_rankOnly_annihilator {n : Type*} [Fintype n] [LinearOrder n] [DecidableEq n]
    (x : n→K) (B : Matrix n n K) (hB : B.IsLowerTriangular) :
    ∃ p : K[X],p.Monic ∧ p.natDegree≤3*(Matrix.diagonal x*B-B*Matrix.diagonal x-B^2).rank+2 ∧
      aeval B p=0 := by
  let e := (Fintype.orderIsoFinOfCardEq n rfl).symm
  let E := Matrix.reindexAlgEquiv K K e.toEquiv
  have hx : E (Matrix.diagonal x)=Matrix.diagonal (fun i=>x (e.symm i)) :=
    Matrix.submatrix_diagonal_equiv _ _
  have he : (E B).IsLowerTriangular := fun i j hij=>hB (e.symm.strictMono hij)
  obtain ⟨p,hp,hd,ha⟩ := rankOnly_annihilator (fun i=>x (e.symm i)) (E B) he
  have hres : E (Matrix.diagonal x*B-B*Matrix.diagonal x-B^2)=
      Matrix.diagonal (fun i=>x (e.symm i))*E B-E B*Matrix.diagonal (fun i=>x (e.symm i))-(E B)^2 := by
    rw [map_sub,map_sub,map_mul,map_mul,map_pow,hx]
  rw [← hres,Matrix.coe_reindexAlgEquiv,Matrix.rank_reindex] at hd
  refine ⟨p,hp,hd,?_⟩
  apply E.injective
  rw [map_zero,← Polynomial.aeval_algHom_apply]
  exact ha

/-- Weak triangular V-stop power allowance: the compressed commutator
rank q gives the finite allowance m=3q+2 for arbitrary primitive runs. -/
theorem rankOnly_compressed_power_reduction {n : Type*} [Fintype n] [LinearOrder n] [DecidableEq n]
    (D : ℕ → Submodule K E) (B : End K E)
    (x : n→K) (b : Matrix n n K)
    (hb : b.IsLowerTriangular)
    (π : E →ₗ[K] (n→K)) (ι : (n→K) →ₗ[K] E)
    (hD : Monotone D) (hB : ∀ a z,z∈D a→B z∈D (a+1))
    (q r : ℕ) (hq : (Matrix.diagonal x*b-b*Matrix.diagonal x-b^2).rank≤q)
    (hι : ∀ y,B (ι y)-ι (b.mulVecLin y)∈D r)
    (V : Submodule K E) (hV : ∀ z∈V,B z∈V)
    (hπ : ∀ z∈V,z-ι (π z)∈D r)
    (z : E) (hz : z∈V) (hDz : z∈D (r+2)) (k : ℕ) :
    (B^k) z∈D (r+(3*q+2)+1) := by
  obtain ⟨p,hp,hd,ha⟩ := ordered_rankOnly_annihilator x b hb
  have hb0 : aeval b.mulVecLin p=0 := by
    apply LinearMap.ext
    intro v
    have hh : (aeval b p).mulVecLin v=0 := by rw [ha,Matrix.mulVecLin_zero,LinearMap.zero_apply]
    have he (g : K[X]) : (aeval b g).mulVecLin=aeval b.mulVecLin g := by
      induction g using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add,map_add,Matrix.mulVecLin_add,hp,hq]
      | monomial j c =>
        rw [Polynomial.aeval_monomial,Polynomial.aeval_monomial,
          Matrix.mulVecLin_mul,matrix_mulVecLin_pow]
        have hscalar : (algebraMap K (Matrix n n K) c).mulVecLin =
            (algebraMap K (End K (n→K)) c) := by
          apply LinearMap.ext
          intro w
          funext i
          rw [Matrix.algebraMap_eq_diagonal,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
          rfl
        rw [hscalar]
        rfl
    rw [he p] at hh
    exact hh
  have hdeg : p.natDegree≤3*q+2 := by omega
  exact annihilator_power_reduction D B hD hB V hV r (3*q+2) p hp hdeg
    (compressed_annihilator_lift D B b.mulVecLin π ι hD hB r hι V hπ p _ hdeg hb0)
    z hz hDz k

end
end RKResearch.Certified.Graded.Chronological
