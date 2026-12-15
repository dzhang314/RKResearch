module

public import RKCert.ReviewedNative.Chronological.AnchoredPrefixKernel
import Lean.Elab.Tactic.Omega

public section

/-! # The common clock and primitive kernel at the first-deficient exit

An error cannot be supported wholly on the last block, since its
coordinates before that block already detect it. In particular the
error quotient loses no information about the clock on the block kernel. -/

namespace RKResearch.Certified.Graded.Chronological

open Module Reverse
open scoped Matrix

variable {K : Type*} [Field K] {n d g : ℕ}

/-- The clock followed by the same prefix error quotient as the primitive. -/
@[expose] noncomputable def prefixClock (x : Fin n → K) (W : Submodule K (Fin n → K))
    (c : ℕ) : (PhysicalPrefix n c → K) →ₗ[K] ((PhysicalPrefix n c → K) ⧸ prefixErrors W c) :=
  (prefixErrors W c).mkQ.comp (LinearMap.mulLeft K (fun i => x i.val))

private theorem read_of_vanishing_head (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0)
    (b : ℕ) {w : Fin (d+1) → K} (hw : w ∈ P.W)
    (zero : ∀ i : PhysicalPrefix (d+1) b, w i.val = 0) :
    ∀ v ∈ rowPrefix K (d+1) b, row v (P.primitiveMatrix.mulVecLin w) = 0 := by
  intro v hv
  rw [row_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hit : i.val < b
  · suffices h : (P.primitiveMatrix.mulVecLin w) i = 0 by rw [h,mul_zero]
    change (∑ j, P.B i j*w j)=0
    apply Finset.sum_eq_zero
    intro j _
    by_cases use : i.val < j.val
    · rw [tri _ _ use,zero_mul]
    · by_cases jz : j = 0
      · rw [jz,origin _ hw,mul_zero]
      · have nz : 0 < j.val := by
          by_contra! h
          exact jz (Fin.ext (le_antisymm h (Nat.zero_le _)))
        rw [zero ⟨j,nz,by omega⟩,mul_zero]
  · rw [mem_rowPrefix.mp hv _ hit,zero_mul]

/-- The terminal prefix primitive is onto its error quotient, which is
injective on its kernel. Its joint kernel with the clock is exactly
the zero-clock part of the extended final-block primitive kernel. -/
theorem ResidualBand.first_deficient_prefix_pencil (P : ResidualBand K d g)
    (tri : ∀ i j, i.val < j.val → P.B i j = 0)
    (origin : ∀ w ∈ P.W, w 0 = 0) (top : P.TopPaid)
    (large : 2 ≤ g) (near : 2*g*g+5*g ≤ d+1) :
    let T := P.bandTransport.vecMulLinear
    let C := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T (C ⊓ annih P.W)
    let b := g*g+3*g
    let c := g*g+5*g
    let J := {i : Fin (d+1) // b ≤ i.val ∧ i.val < c}
    let D := (P.primitiveMatrix.submatrix (Subtype.val : J → Fin (d+1))
      (Subtype.val : J → Fin (d+1))).mulVecLin
    let X := LinearMap.mulLeft K (fun j : J => P.x j.val)
    let f : J ↪ PhysicalPrefix (d+1) c :=
      ⟨fun j => ⟨j.val,by have := j.property.1; omega, j.property.2⟩,
        fun _ _ eq => Subtype.ext (congrArg (fun x : PhysicalPrefix (d+1) c => x.val) eq)⟩
    rowIngress T 0 (e (g-1)+1) (e g) < g →
      let Q := prefixPrimitive P.primitiveMatrix P.W c
      let Y := prefixClock P.x P.W c
      Function.Surjective Q ∧ Disjoint Q.ker (prefixErrors P.W c) ∧
        (Q.ker ⊓ Y.ker : Submodule K (PhysicalPrefix (d+1) c → K)) =
          (D.ker ⊓ X.ker : Submodule K (J → K)).map (extendColumn f) := by
  classical
  intro T C e b c J D X f short Q Y
  let R := annih P.primitiveSpace
  let I := PhysicalPrefix (d+1) c
  let ρ : (Fin (d+1) → K) →ₗ[K] (I → K) := LinearMap.funLeft K K Subtype.val
  let W := prefixErrors P.W c
  let E := extendColumn (K := K) f
  let x : I → K := fun i => P.x i.val
  obtain ⟨wRank,head,_,_,_,headRead⟩ := P.first_deficient_block tri origin top large near short
  obtain ⟨ker,kRank⟩ := P.first_deficient_prefix_kernel tri origin top large near short
  change e g+1 = b at head
  change ∀ w ∈ P.W, (∀ v ∈ rowPrefix K (d+1) (e g+1) ⊓ R,
    row v (P.primitiveMatrix.mulVecLin w)=0) → w=0 at headRead
  rw [head] at headRead
  have headLess : b ≤ c := by dsimp only [b,c]; omega
  have visible (w : Fin (d+1) → K) (hw : w ∈ P.W)
      (z : ∀ i : I, i.val.val < b → ρ w i = 0) : w = 0 := by
    refine headRead w hw (fun v hv => read_of_vanishing_head P tri origin b hw ?_ v hv.1)
    intro i
    exact z ⟨i.val,i.property.1,i.property.2.trans_le headLess⟩ i.property.2
  have inj : Function.Injective (ρ.domRestrict P.W) := by
    intro u v eq
    apply Subtype.ext
    apply sub_eq_zero.mp
    refine visible (u.val-v.val) (P.W.sub_mem u.property v.property) ?_
    rw [map_sub,show ρ u.val = ρ v.val from eq,sub_self]
    exact fun _ _ => rfl
  have eRank : finrank K W = g := by
    have h := LinearMap.finrank_range_of_inj inj
    rwa [LinearMap.range_domRestrict,wRank] at h
  have onto : Function.Surjective Q := by
    apply LinearMap.range_eq_top.mp
    have rk := Q.finrank_range_add_finrank_ker
    have qt := W.finrank_quotient_add_finrank
    change finrank K ((I → K) ⧸ W) + finrank K W = finrank K (I → K) at qt
    change finrank K Q.ker = g at kRank
    rw [kRank] at rk
    rw [eRank] at qt
    exact Submodule.eq_of_le_of_finrank_le le_top (by
      rw [finrank_top]
      exact (Nat.add_right_cancel (qt.trans rk.symm)).le)
  have endOnly (v : J → K) (i : I) (no : i.val.val < b) : E v i=0 := by
    change Function.extend f v 0 i=0
    have miss : ¬∃ j, f j = i := by
      rintro ⟨j,h⟩
      have eq : j.val = i.val := congrArg (fun t : I => t.val) h
      exact (not_le_of_gt no) (eq ▸ j.property.1)
    rw [Function.extend_apply' _ _ _ miss,Pi.zero_apply]
  have restrict (v : J → K) (j : J) : E v (f j)=v j := f.injective.extend_apply v 0 j
  have vanish (u : I → K) (hu : u ∈ W) (small : ∀ i : I, i.val.val < b → u i = 0) : u=0 := by
    obtain ⟨w,hw,rfl⟩ := hu
    change ∀ i : I, i.val.val < b → ρ w i = 0 at small
    rw [visible w hw small,map_zero]
  change Q.ker = D.ker.map E at ker
  refine ⟨onto,disjoint_iff.mpr ?_,?_⟩
  · apply eq_bot_iff.mpr
    intro u hu
    obtain ⟨v,_,rfl⟩ := ker ▸ hu.1
    exact (Submodule.mem_bot K).mpr (vanish _ hu.2 (endOnly v))
  · apply le_antisymm
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := ker ▸ hu.1
      have hy : x*E v ∈ W := by
        apply (Submodule.Quotient.mk_eq_zero W).mp
        exact LinearMap.mem_ker.mp hu.2
      have z := vanish _ hy (fun i hi => by rw [Pi.mul_apply,endOnly v i hi,mul_zero])
      refine ⟨v,⟨hv,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
      funext j
      have eq := congrFun z (f j)
      change P.x j.val * E v (f j)=0 at eq
      rw [restrict] at eq
      exact eq
    · rintro _ ⟨v,hv,rfl⟩
      refine ⟨ker.symm ▸ Submodule.mem_map_of_mem hv.1, LinearMap.mem_ker.mpr ?_⟩
      have zero : x*E v=0 := by
        funext i
        by_cases hi : b ≤ i.val.val
        · let j : J := ⟨i.val,hi,i.property.2⟩
          have eq : f j=i := Subtype.ext rfl
          rw [← eq,Pi.mul_apply,restrict]
          exact congrFun (LinearMap.mem_ker.mp hv.2) j
        · rw [Pi.mul_apply,endOnly v i (Nat.lt_of_not_ge hi),mul_zero,Pi.zero_apply]
      change W.mkQ (x*E v)=0
      rw [zero,map_zero]

end RKResearch.Certified.Graded.Chronological
