module

public import RKCert.ReviewedNative.Chronological.ScalarEndpointProfile
public import RKCert.ReviewedNative.Chronological.AnchoredRationalEndpointPlane
import Lean.Elab.Tactic.Omega

public section

/-! # An actual first-deficient scalar exit entrance -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

/-- It suffices to put the literal final projection of the actual
guarded kernel in one polynomial column span and exhibit two
independent affine coordinates. The existing exact endpoint
equivalence supplies detection, so no separate rank-one or
Bézout assumption is required. -/
theorem ResidualBand.first_deficient_cofactor_of_affine_final_span
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    let t := g-finrank K H
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    IsCompl G.ker H →
    let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ) (L.toLinearMap.comp T)
      (L.toLinearMap.comp B) G
    let τ := algebraMap K[X] (RatFunc K)
    let E := (A.map τ).mulVecLin.ker
    ∀ (bad : Finset K) (p : I → K[X]) (j i₀ i₁ : I) (a₀ a₁ b₀ b₁ : K),
      0 ∉ bad →
      (∀ a ∈ bad, 2 ≤ finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
      p j ≠ 0 →
      (∀ w ∈ E, ∃ s : RatFunc K, ∀ i, w (Fin.last t,i)=s*τ (p i)) →
      p i₀=C a₀+C a₁*X →
      p i₁=C b₀+C b₁*X →
      a₀*b₁-a₁*b₀ ≠ 0 →
      finrank (RatFunc K) E=1 ∧
      (p j).natDegree+bad.card+5 ≤ 2*g*g+5*g-1 ∧
      (p j).natDegree+bad.card+2*g+(finrank K H)*(g-1) ≤ 2*g*g+5*g := by
  classical
  intro T₀ C₀ e c I W B T H t short split A τ E bad p j i₀ i₁ a₀ a₁ b₀ b₁
    off high pivot profile affine₀ affine₁ independent
  obtain ⟨_,_,_,_,_,⟨last,elast⟩⟩ :=
    P.first_deficient_moving_plane_with_final_equiv anchor origin units top tri large near
      G ontoG L short split
  let f : I → Fin (t+1) × I := fun i => (Fin.last t,i)
  have visible : Set.InjOn (fun w i => w (f i)) (E : Set ((Fin (t+1) × I) → RatFunc K)) := by
    intro x hx y hy eq
    exact congrArg Subtype.val (last.injective (Subtype.ext
      ((elast ⟨x,hx⟩).trans (eq.trans (elast ⟨y,hy⟩).symm))))
  have nz := P.first_deficient_rational_kernel anchor origin units top tri large near
    G ontoG L short split
  have en : E ≠ ⊥ := by
    change 1 ≤ finrank (RatFunc K) E at nz
    intro e
    rw [e,finrank_bot] at nz
    omega
  obtain ⟨w,hw,w0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot en
  have j0 : τ (p j) ≠ 0 := RatFunc.algebraMap_ne_zero pivot
  have live : w (f j) ≠ 0 := by
    intro z
    obtain ⟨s,hs⟩ := profile w hw
    have eq := hs j
    change w (f j) = _ at eq
    have sz : s=0 := (mul_eq_zero.mp (eq.symm.trans z)).resolve_right j0
    apply w0
    apply visible hw (E.zero_mem)
    funext i
    change w (f i) = 0
    rw [hs i,sz,zero_mul]
  obtain ⟨v,hv,line,ratio⟩ := normalized_kernel_line_of_final_profile E f p j pivot
    visible profile ⟨w,hw,live⟩
  have v0 : v ≠ 0 := by
    intro z
    have one : v (f j)=1 := (ratio j).trans (div_self j0)
    rw [z,Pi.zero_apply] at one
    exact zero_ne_one one
  have eq : E = Submodule.span (RatFunc K) {v} := by
    apply le_antisymm
    · intro w hw
      obtain ⟨a,rfl⟩ := line w hw
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · apply Submodule.span_le.mpr
      intro w hw
      exact (Set.mem_singleton_iff.mp hw).symm ▸ hv
  have rank : finrank (RatFunc K) E=1 := by
    rw [eq]
    exact finrank_span_singleton v0
  obtain ⟨u,bezout⟩ := polynomial_profile_bezout_of_affine_pair p i₀ i₁
    a₀ a₁ b₀ b₁ affine₀ affine₁ independent
  exact ⟨rank,P.first_deficient_scalar_cofactor_budget anchor origin units top tri large near
    G ontoG L short split bad v p u j off high pivot (LinearMap.mem_ker.mp hv) line ratio bezout⟩

end RKResearch.Certified.Graded.Chronological
