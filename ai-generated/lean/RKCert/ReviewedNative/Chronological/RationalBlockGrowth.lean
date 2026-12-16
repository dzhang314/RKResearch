module

public import RKCert.ReviewedNative.Chronological.RationalPencilDegree
public import RKCert.ReviewedNative.Chronological.RationalRegularResidueRead
import Lean.Elab.Tactic.Omega

public section

/-! # Two degrees of growth across a full block

A clock-commuting square-zero block forces growth without evaluating
any rational functions at infinity: apply the primitive once, then
use the fact that the two earlier reads jointly detect the head. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K : Type*} [Field K]

private theorem add_degree_le {f g : RatFunc K} {d : ℤ} (hd : 0 ≤ d)
    (hf : f.intDegree ≤ d) (hg : g.intDegree ≤ d) : (f+g).intDegree ≤ d := by
  by_cases zg : g=0
  · simpa [zg] using hf
  by_cases zs : f+g=0
  · simpa [zs] using hd
  have h : (f+g).intDegree ≤ max f.intDegree g.intDegree := by
    solve_by_elim only [RatFunc.intDegree_add_le, zg, zs]
  exact h.trans (max_le hf hg)

private theorem sub_degree_le {f g : RatFunc K} {d : ℤ} (hd : 0 ≤ d)
    (hf : f.intDegree ≤ d) (hg : g.intDegree ≤ d) : (f-g).intDegree ≤ d := by
  rw [sub_eq_add_neg]
  exact add_degree_le hd hf (by simpa using hg)

private theorem x_mul_degree_le {f : RatFunc K} {d : ℤ} (hd : 0 ≤ d) (hf : f.intDegree ≤ d) :
    (RatFunc.X*f).intDegree ≤ d+1 := by
  by_cases f0 : f=0
  · simp [f0]; omega
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero f0, RatFunc.intDegree_X]
  omega

private theorem degree_le_of_x_mul {f : RatFunc K} {d : ℤ} (hd : 0 ≤ d)
    (hf : (RatFunc.X*f).intDegree ≤ d+1) : f.intDegree ≤ d := by
  by_cases f0 : f=0
  · simpa [f0] using hd
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero f0, RatFunc.intDegree_X] at hf
  omega

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

-- The same calculation controls the regular constant term when the
-- corrected coupling is injective only modulo the block image.
private theorem affineBlock_mul_coupling_degree_le
    (C B : Matrix κ κ K) (E A : Matrix κ ι K)
    (nil : B*B = 0) (comm : B*C = C*B)
    (u : ι → RatFunc K) (v : κ → RatFunc K)
    (block : rationalRead C v - (RatFunc.X : RatFunc K) • rationalRead B v =
      rationalRead E u + (RatFunc.X : RatFunc K) • rationalRead A u)
    (d : ℤ) (nonneg : 0 ≤ d) (bound : ∀ i, (u i).intDegree ≤ d)
    (cap : ∀ j, (rationalRead C v j).intDegree ≤ d+1) :
    ∀ j, (RatFunc.X * rationalRead (B*A) u j).intDegree ≤ d := by
  have plus : 0 ≤ d+1 := by omega
  have Eu := rationalRead_intDegree_le E u nonneg bound
  have Au := rationalRead_intDegree_le A u nonneg bound
  have Bv : ∀ j, (rationalRead B v j).intDegree ≤ d := by
    intro j
    apply degree_le_of_x_mul nonneg
    have eq := congrFun block j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at eq
    have tel : RatFunc.X * rationalRead B v j =
        rationalRead C v j - (rationalRead E u j + RatFunc.X * rationalRead A u j) := by
      rw [← eq, sub_sub_cancel]
    rw [tel]
    exact sub_degree_le plus (cap j)
      (add_degree_le plus ((Eu j).trans (by omega)) (x_mul_degree_le nonneg (Au j)))
  have reduced := congrArg (rationalRead B) block
  simp only [LinearMap.map_sub, LinearMap.map_add, LinearMap.map_smul,
    ← LinearMap.comp_apply, ← rationalRead_mul, nil, comm, rationalRead_zero,
    LinearMap.zero_apply, smul_zero, sub_zero] at reduced
  have CBv := rationalRead_intDegree_le C (rationalRead B v) nonneg Bv
  have BEu := rationalRead_intDegree_le (B*E) u nonneg bound
  intro j
  have eq := congrFun reduced j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rationalRead_mul,
    LinearMap.comp_apply] at eq
  have tel : RatFunc.X * rationalRead (B*A) u j =
      rationalRead C (rationalRead B v) j - rationalRead (B*E) u j := by
    apply (eq_sub_iff_add_eq).mpr
    simpa only [rationalRead_mul, LinearMap.comp_apply, add_comm] using eq.symm
  rw [tel]
  exact sub_degree_le nonneg (CBv j) (BEu j)

/-- In a square-zero commuting block with a one-degree clock cap,
the corrected coupling of a regular head residue lies in the
block primitive kernel. -/
theorem affineBlock_regular_coupling_residue
    (C B : Matrix κ κ K) (E A : Matrix κ ι K)
    (nil : B*B = 0) (comm : B*C = C*B)
    (u : ι → RatFunc K) (v : κ → RatFunc K)
    (block : rationalRead C v - (RatFunc.X : RatFunc K) • rationalRead B v =
      rationalRead E u + (RatFunc.X : RatFunc K) • rationalRead A u)
    (regular : ∀ i, (u i).intDegree ≤ 0)
    (cap : ∀ j, (rationalRead C v j).intDegree ≤ 1) :
    infinityResidue ∘ u ∈ (B*A).mulVecLin.ker := by
  have bound := affineBlock_mul_coupling_degree_le C B E A nil comm u v block
    0 le_rfl regular cap
  apply LinearMap.mem_ker.mpr
  funext j
  rw [← (rationalRead_regular_residue (B*A) u regular j).2, Pi.zero_apply]
  apply infinityResidue_eq_zero_of_below
  by_cases z : rationalRead (B*A) u j=0
  · exact Or.inl z
  · right
    have q := bound j
    rw [RatFunc.intDegree_mul RatFunc.X_ne_zero z, RatFunc.intDegree_X] at q
    omega

private theorem affineBlock_grows_two_positive
    (T D : Matrix η ι K) (C B : Matrix κ κ K) (E A : Matrix κ ι K)
    (nil : B*B = 0) (comm : B*C = C*B)
    (detect : Disjoint D.mulVecLin.ker (B*A).mulVecLin.ker)
    (a : K) (u : ι → RatFunc K) (v : κ → RatFunc K)
    (head : u ∈ rationalPencilKernel T D a)
    (block : rationalRead C v - (RatFunc.X : RatFunc K) • rationalRead B v =
      rationalRead E u + (RatFunc.X : RatFunc K) • rationalRead A u)
    (d : ℤ) (positive : 0 < d) (bound : ∀ i, (u i).intDegree ≤ d)
    (peak : ∃ i, (u i).intDegree = d) :
    ∃ j, d+1 < (rationalRead C v j).intDegree := by
  by_contra! no
  have minus : 0 ≤ d-1 := by omega
  have BAX := affineBlock_mul_coupling_degree_le C B E A nil comm u v block d positive.le bound no
  have BAu : ∀ j, (rationalRead (B*A) u j).intDegree ≤ d-1 := by
    intro j
    apply degree_le_of_x_mul minus
    exact (BAX j).trans (by omega)
  have smaller := rationalPencil_intDegree_le_of_read T D (B*A) detect a u head minus BAu
  obtain ⟨i, hi⟩ := peak
  have h := smaller i
  omega

/-- A clock-commuting square-zero block raises the maximum head growth
by at least two, detected on its clock read. The head maximum must
be nonnegative and attained by a nonzero coordinate. The joint
detector is supplied by primitivity on the earlier prefix and
injectivity of the new coupling modulo the block primitive image. -/
theorem affineBlock_grows_two
    (T D : Matrix η ι K) (C B : Matrix κ κ K) (E A : Matrix κ ι K)
    (nil : B*B = 0) (comm : B*C = C*B)
    (detect : Disjoint D.mulVecLin.ker (B*A).mulVecLin.ker)
    (a : K) (u : ι → RatFunc K) (v : κ → RatFunc K)
    (head : u ∈ rationalPencilKernel T D a)
    (block : rationalRead C v - (RatFunc.X : RatFunc K) • rationalRead B v =
      rationalRead E u + (RatFunc.X : RatFunc K) • rationalRead A u)
    (d : ℤ) (nonneg : 0 ≤ d) (bound : ∀ i, (u i).intDegree ≤ d)
    (peak : ∃ i, u i ≠ 0 ∧ (u i).intDegree = d) :
    ∃ j, d+1 < (rationalRead C v j).intDegree := by
  let u' := (RatFunc.X : RatFunc K) • u
  let v' := (RatFunc.X : RatFunc K) • v
  have head' : u' ∈ rationalPencilKernel T D a := Submodule.smul_mem _ _ head
  have block' : rationalRead C v' - (RatFunc.X : RatFunc K) • rationalRead B v' =
      rationalRead E u' + (RatFunc.X : RatFunc K) • rationalRead A u' := by
    simpa only [u', v', LinearMap.map_smul, smul_add, smul_sub] using
      congrArg (fun w : κ → RatFunc K => (RatFunc.X : RatFunc K) • w) block
  have bound' (i) : (u' i).intDegree ≤ d+1 := x_mul_degree_le nonneg (bound i)
  obtain ⟨i, nz, hi⟩ := peak
  have top : (u' i).intDegree = d+1 := by
    change (RatFunc.X * u i).intDegree = d+1
    rw [RatFunc.intDegree_mul RatFunc.X_ne_zero nz, RatFunc.intDegree_X, hi, add_comm]
  obtain ⟨j, hj⟩ := affineBlock_grows_two_positive T D C B E A nil comm detect a u' v'
    head' block' (d+1) (by omega) bound' ⟨i, top⟩
  refine ⟨j, ?_⟩
  change d+1+1 < (rationalRead C ((RatFunc.X : RatFunc K) • v) j).intDegree at hj
  rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul] at hj
  by_cases z : rationalRead C v j = 0
  · simp [z] at hj
    omega
  rw [RatFunc.intDegree_mul RatFunc.X_ne_zero z, RatFunc.intDegree_X] at hj
  omega

end RKResearch.Certified.Graded.Chronological
