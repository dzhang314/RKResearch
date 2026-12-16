module

public import RKCert.ReviewedNative.RowAnnihilator
import Mathlib.Tactic.Ring

public section

/-! # Left/right pairing on a finite proper-clock transfer -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Reverse

variable {K J β : Type*} [Field K] [Fintype J] [Fintype β]

/-- An injective clock-intertwining read permits filtering out every
other clock by multiplying by its linear factor. No algebraic closure
is needed. In particular a nonzero left eigendirection pairs with a
right eigendirection at the very same clock, and it sees only that
clock's read. -/
theorem proper_clock_left_eigen_pairing (clk : J → K) (U : Matrix J β K)
    (G₀ : Matrix β β K) (inj : Function.Injective U.mulVecLin)
    (law : ∀ i j, (U*G₀) i j=clk i*U i j) (ξ : K) (l : β → K)
    (left : l ᵥ* G₀=ξ • l) :
    (∀ v, (∀ i, clk i=ξ → (U *ᵥ v) i=0) → row l v=0) ∧
    (l≠0 → ∃ z, G₀ *ᵥ z=ξ • z ∧ row l z≠0) := by
  classical
  have comm (v : β → K) (i : J) : (U *ᵥ (G₀ *ᵥ v)) i=clk i*(U *ᵥ v) i := by
    rw [Matrix.mulVec_mulVec]
    change (∑ j, (U*G₀) i j*v j)=clk i*(∑ j, U i j*v j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [law,mul_assoc])
  have onLeft (v : β → K) : row l (G₀ *ᵥ v)=ξ*row l v := by
    rw [row_apply,row_apply,Matrix.dotProduct_mulVec,left,smul_dotProduct,smul_eq_mul]
  have filtered (S : Finset K) (offXi : ξ∉S) (v : β → K) :
      ∃ a≠(0:K), ∃ z : β → K,
        (∀ i, clk i∈S → (U *ᵥ z) i=0) ∧
        (∀ i, clk i=ξ → (U *ᵥ z) i=a*(U *ᵥ v) i) ∧
        row l z=a*row l v := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1,one_ne_zero,v,?_,fun _ _ => (one_mul _).symm,(one_mul _).symm⟩
      simp
    | insert b S fresh ih =>
      have omitS : ξ∉S := fun h => offXi (Finset.mem_insert_of_mem h)
      have ne : ξ≠b := by
        intro h
        apply offXi
        rw [h]
        exact Finset.mem_insert_self _ _
      obtain ⟨a,a0,z,zS,zξ,zL⟩ := ih omitS
      let t : β → K := (G₀ *ᵥ z)-b • z
      have read (i : J) : (U *ᵥ t) i=(clk i-b)*(U *ᵥ z) i := by
        change (U.mulVecLin ((G₀ *ᵥ z)-b • z)) i=_
        rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul]
        exact congrArg (fun x => x-b*(U *ᵥ z) i) (comm z i)
      refine ⟨(ξ-b)*a,mul_ne_zero (sub_ne_zero.mpr ne) a0,t,?_,?_,?_⟩
      · intro i hi
        rw [read]
        rcases Finset.mem_insert.mp hi with hit | old
        · rw [hit,sub_self,zero_mul]
        · rw [zS i old,mul_zero]
      · intro i hi
        rw [read,zξ i hi,hi,mul_assoc]
      · change row l ((G₀ *ᵥ z)-b • z)=_
        rw [map_sub,onLeft,map_smul,smul_eq_mul,zL]
        ring
  let S := (Finset.univ.image clk).erase ξ
  have offXi : ξ∉S := by simp [S]
  have member (i : J) (h : clk i≠ξ) : clk i∈S :=
    Finset.mem_erase.mpr ⟨h,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
  constructor
  · intro v hv
    obtain ⟨a,a0,z,zS,zξ,zL⟩ := filtered S offXi v
    have uz : U.mulVecLin z=0 := by
      funext i
      change (U *ᵥ z) i=0
      by_cases eq : clk i=ξ
      · rw [zξ i eq,hv i eq,mul_zero]
      · exact zS i (member i eq)
    have z0 : z=0 := inj (uz.trans (map_zero _).symm)
    rw [z0,map_zero] at zL
    exact (mul_eq_zero.mp zL.symm).resolve_left a0
  · intro ln
    obtain ⟨j,n⟩ : ∃ j, l j≠0 := by
      by_contra! all
      exact ln (funext all)
    let v := coordinate (K := K) j
    have lv : row l v≠0 := by
      change row l (coordinate j)≠0
      rwa [row_coordinate]
    obtain ⟨a,a0,z,zS,_,zL⟩ := filtered S offXi v
    refine ⟨z,inj ?_,by rw [zL]; exact mul_ne_zero a0 lv⟩
    funext i
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change (U *ᵥ (G₀ *ᵥ z)) i=ξ*(U *ᵥ z) i
    rw [comm]
    by_cases eq : clk i=ξ
    · rw [eq]
    · rw [zS i (member i eq),mul_zero,mul_zero]

end RKResearch.Certified.Graded.Chronological
