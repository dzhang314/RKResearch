module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # An affine model room with a missing node forces an eigenline -/
namespace RKCert.Forward.AffineMissingModel

variable {K ι : Type*} [Field K]

/-- At a missing node, a nonvanishing commutator direction kills the
scalar commutator read. Three distinct supporting clocks then compare
the two affine fits and kill the slope of the first one. -/
theorem missing_model_read_and_affine_slope
    (c z u : ι → K) (a m A B D E : K)
    (comm : ∀ i,
      (D+E*c i)*z i - c i*((A+B*c i)*z i) =
        (c i-a)*z i-m*u i)
    (missing : ∃ o,z o=0 ∧ u o≠0)
    {i j k : ι} (zi : z i≠0) (zj : z j≠0) (zk : z k≠0)
    (ij : c i≠c j) (ik : c i≠c k) (jk : c j≠c k) :
    m=0 ∧ B=0 := by
  obtain ⟨o,zo,uo⟩ := missing
  have product : m*u o=0 := by
    simpa only [zo,mul_zero,sub_zero,zero_sub,neg_eq_zero] using (comm o).symm
  have m0 : m=0 := (mul_eq_zero.mp product).resolve_right uo
  have on (l : ι) (zl : z l≠0) :
      (D+E*c l) - c l*(A+B*c l)=c l-a := by
    apply mul_right_cancel₀ zl
    simpa only [sub_mul,mul_assoc,m0,zero_mul,sub_zero] using comm l
  have secant (l r : ι) (zl : z l≠0) (zr : z r≠0) (ne : c l≠c r) :
      E-A-1-B*(c l+c r)=0 := by
    have paid : (c l-c r)*(E-A-1-B*(c l+c r))=0 := by
      linear_combination on l zl - on r zr
    exact (mul_eq_zero.mp paid).resolve_left (sub_ne_zero.mpr ne)
  have paid : B*(c j-c k)=0 := by
    linear_combination secant i k zi zk ik - secant i j zi zj ij
  exact ⟨m0,(mul_eq_zero.mp paid).resolve_right (sub_ne_zero.mpr jk)⟩

/-- Coordinate form of the missing-support part of the affine primitive
test. The hypotheses are the two truthful affine spans after shifting
the clock, not an assumed value for their first fit coefficient. -/
theorem missing_affine_model_forces_eigenline
    (c z u : ι → K) (a : K)
    (H : (ι → K) →ₗ[K] (ι → K)) (read : (ι → K) →ₗ[K] K)
    (injective : Function.Injective H)
    (comm : ∀ (v : ι → K) i,
      H (fun j=>c j*v j) i - c i*H v i = v i-read v*u i)
    (first : ∃ A B : K, ∀ i,
      H (fun j=>(c j-a)*z j) i=(A+B*c i)*z i)
    (second : ∃ D E : K, ∀ i,
      H (fun j=>(c j-a)*(c j*z j)) i=(D+E*c i)*z i)
    (missing : ∃ o,z o=0 ∧ u o≠0)
    {i j k : ι} (zi : z i≠0) (zj : z j≠0) (zk : z k≠0)
    (ij : c i≠c j) (ik : c i≠c k) (jk : c j≠c k) :
    read (fun j=>(c j-a)*z j)=0 ∧
      ∃ A : K,A≠0 ∧ ∀ i,H (fun j=>(c j-a)*z j) i=A*z i := by
  obtain ⟨A,B,first⟩ := first
  obtain ⟨D,E,second⟩ := second
  let w : ι → K := fun j=>(c j-a)*z j
  have mul_w : (fun j=>c j*w j)=(fun j=>(c j-a)*(c j*z j)) := by
    funext j
    dsimp only [w]
    ring
  have paid (l : ι) :
      (D+E*c l)*z l-c l*((A+B*c l)*z l) =
        (c l-a)*z l-read w*u l := by
    have h := comm w l
    have fw : H w l=(A+B*c l)*z l := first l
    rw [mul_w,second l,fw] at h
    exact h
  obtain ⟨zero,slope⟩ :=
    missing_model_read_and_affine_slope c z u a (read w) A B D E
      paid missing zi zj zk ij ik jk
  have fit (l : ι) : H w l=A*z l := by
    simpa only [slope,zero_mul,add_zero] using first l
  have wn : w≠0 := by
    intro e
    have each (l : ι) (zl : z l≠0) : c l=a := by
      have v : (c l-a)*z l=0 := by
        simpa only [w,Pi.zero_apply] using congrFun e l
      exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_right zl)
    exact ij ((each i zi).trans (each j zj).symm)
  have An : A≠0 := by
    intro e
    apply wn
    apply injective
    rw [map_zero]
    funext l
    rw [fit l,e,zero_mul,Pi.zero_apply]
  exact ⟨zero,A,An,fit⟩

#print axioms missing_model_read_and_affine_slope
#print axioms missing_affine_model_forces_eigenline

end RKCert.Forward.AffineMissingModel
end
