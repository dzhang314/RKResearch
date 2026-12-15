module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixPencil
import Lean.Elab.Tactic.Omega

public section

/-! # The leading no-predecessor intersection at the terminal cut -/

namespace RKResearch.Certified.Graded.Chronological

open Module Reverse

/-- A diagonal clock cannot map a vector to a nonzero zero-clock
vector. This remains true after a read injective on an invariant
subspace, on both sides of the intersection. -/
theorem diagonalClock_no_predecessor {K ι Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    (x : ι → K) (S : Submodule K (ι → K)) (P : (ι → K) →ₗ[K] Q)
    (visible : Disjoint S P.ker) (stable : ∀ v ∈ S, x*v ∈ S) :
    let X := LinearMap.mulLeft K x
    let T := P.comp X
    Disjoint (S.map T) ((S ⊓ T.ker : Submodule K (ι → K)).map P) := by
  intro X T
  apply Submodule.disjoint_def.mpr
  rintro z ⟨u,hu,eq₁⟩ ⟨v,hv,eq₂⟩
  have detect {w : ι → K} (hw : w ∈ S) (zero : P w = 0) : w = 0 :=
    Submodule.disjoint_def.mp visible w hw (LinearMap.mem_ker.mpr zero)
  have Xv : X v = 0 := detect (stable v hv.1) (LinearMap.mem_ker.mp hv.2)
  have eq : X u = v := by
    apply sub_eq_zero.mp
    apply detect (S.sub_mem (stable u hu) hv.1)
    rw [map_sub, show P (x*u) = z from eq₁, eq₂, sub_self]
  have vz : v = 0 := by
    funext i
    have vi := congrFun Xv i
    change x i*v i = 0 at vi
    by_cases hi : x i = 0
    · rw [← eq]
      change x i*u i = 0
      rw [hi,zero_mul]
    · exact (mul_eq_zero.mp vi).resolve_left hi
  rw [← eq₂,vz,map_zero]

/-- Zero extension of columns commutes with the restricted diagonal
clock, without any assumption on the clock labels. -/
theorem diagonalClock_extendColumn {K ι J : Type*} [Field K]
    (f : J ↪ ι) (x : ι → K) (w : J → K) :
    x * extendColumn f w = extendColumn f ((x ∘ f) * w) := by
  funext i
  change x i*Function.extend f w 0 i = Function.extend f ((x ∘ f)*w) 0 i
  by_cases hit : ∃ j, f j = i
  · obtain ⟨j,rfl⟩ := hit
    simp only [f.injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ hit,Function.extend_apply' _ _ _ hit,Pi.zero_apply,mul_zero]

/-- On the actual terminal primitive kernel the diagonal clock
preserves the supported full-block columns. -/
theorem ResidualBand.first_deficient_prefix_clock_stable {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      let D := prefixPrimitive P.primitiveMatrix P.W c
      ∀ v ∈ D.ker, (fun i : I => P.x i.val) * v ∈ D.ker := by
  classical
  intro T₀ C₀ e c I short D
  let b := g*g+3*g
  let J := {i : Fin (d+1) // b ≤ i.val ∧ i.val < c}
  let f : J ↪ I := ⟨fun i => ⟨i.val,by have := i.property.1; omega,i.property.2⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun i : I => i.val) eq)⟩
  let B := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
    (Subtype.val : J → Fin (d+1))).mulVecLin
  let x : I → K := fun i => P.x i.val
  have ker := (P.first_deficient_prefix_kernel tri origin top large near short).1
  change D.ker = B.ker.map (extendColumn f) at ker
  obtain ⟨_,_,comm⟩ := P.first_deficient_columns tri origin top large near short
  rw [ker]
  rintro _ ⟨w,hw,rfl⟩
  change x * extendColumn f w ∈ _
  rw [diagonalClock_extendColumn]
  apply Submodule.mem_map_of_mem
  apply LinearMap.mem_ker.mpr
  change B ((x ∘ f)*w) = 0
  have eq : B ((x ∘ f)*w) = (x ∘ f)*B w := comm w
  rw [eq,LinearMap.mem_ker.mp hw,mul_zero]

/-- The leading terminal clock image of the primitive kernel meets
the quotient image of its common zero-clock part only at zero. -/
theorem ResidualBand.first_deficient_clock_no_predecessor {K : Type*} [Field K] {d g : ℕ}
    (P : ResidualBand K d g) (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (Reverse.annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ Reverse.annih P.W)
    let c := g*g+5*g
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
      let W := prefixErrors P.W c
      let D := prefixPrimitive P.primitiveMatrix P.W c
      let T := prefixClock P.x P.W c
      Disjoint (D.ker.map T) ((D.ker ⊓ T.ker : Submodule K (PhysicalPrefix (d+1) c → K)).map W.mkQ) := by
  intro T₀ C₀ e c short W D T
  have visible := (P.first_deficient_prefix_pencil tri origin top large near short).2.1
  have stable := P.first_deficient_prefix_clock_stable tri origin top large near short
  have h : Disjoint D.ker W.mkQ.ker := by
    rw [Submodule.ker_mkQ]
    exact visible
  exact diagonalClock_no_predecessor (fun i : PhysicalPrefix (d+1) c => P.x i.val)
    D.ker W.mkQ h stable

end RKResearch.Certified.Graded.Chronological
