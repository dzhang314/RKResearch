module
public import RKCert.ReviewedNative.Chronological.MixedPrincipalPrefix

public section
namespace RKResearch.Certified.Graded.Chronological
open Module Matrix Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

theorem suffix_column_dimension (a : Fin n) (U : Submodule K (Fin n → K)) :
    finrank K ↥(U ⊓ chronologicalSuffix (K:=K) a) ≤ Fintype.card {i : coordinatePivots U // a ≤ i.val} := by
  let W := U ⊓ chronologicalSuffix (K:=K) a
  let R : W →ₗ[K] ({i : coordinatePivots U // a ≤ i.val} → K) :=
    LinearMap.pi fun j => (LinearMap.proj j.val.val).comp W.subtype
  have hR : Function.Injective R := by
    intro f g he
    let f' : U := ⟨f.val,f.property.1⟩
    let g' : U := ⟨g.val,g.property.1⟩
    have he' : pivotCoordinates U f'=pivotCoordinates U g' := by
      funext j
      rw [pivotCoordinates_apply,pivotCoordinates_apply]
      by_cases hj : a≤j.val
      · exact congrFun he ⟨j,hj⟩
      · exact (f.property.2 j.val (lt_of_not_ge hj)).trans (g.property.2 j.val (lt_of_not_ge hj)).symm
    exact Subtype.ext (congrArg (fun h : U => h.val) ((pivotCoordinates U).injective he'))
  simpa only [Module.finrank_fintype_fun_eq_card] using LinearMap.finrank_le_finrank_of_injective hR

theorem invariant_pow_mem {E : Type*} [AddCommGroup E] [Module K E]
    (B : End K E) (W : Submodule K E) (hW : ∀ z∈W,B z∈W)
    (m : ℕ) (z : E) (hz : z∈W) : (B^m) z∈W := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact hW _ ih

theorem matrix_aeval_invariant (B : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) (hW : ∀ z∈W,B.mulVecLin z∈W)
    (p : K[X]) (z : Fin n → K) (hz : z∈W) : (aeval B p).mulVecLin z∈W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,Matrix.mulVecLin_add,LinearMap.add_apply]
    exact W.add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial,Matrix.mulVecLin_mul,LinearMap.comp_apply]
    have hpow : (B^k).mulVecLin=(B.mulVecLin)^k := by
      induction k with
      | zero => simp; rfl
      | succ k ih => rw [pow_succ,pow_succ,Matrix.mulVecLin_mul,ih]; rfl
    rw [hpow]
    have hscalar : (algebraMap K (Matrix (Fin n) (Fin n) K) c).mulVecLin ((B.mulVecLin^k) z) =
        c • ((B.mulVecLin^k) z) := by
      funext i
      rw [Matrix.algebraMap_eq_diagonal,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal]
      rfl
    rw [hscalar]
    exact W.smul_mem c (invariant_pow_mem B.mulVecLin W hW k z hz)

theorem invariant_nilpotent_threshold {E : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (B : End K E) (W : Submodule K E)
    (hW : ∀ z∈W,B z∈W) (z : E) (hz : z∈W)
    (hn : ∃ N : ℕ,(B^N) z=0) (k : ℕ) (hk : finrank K W≤k) : (B^k) z=0 := by
  let b := B.restrict (p:=W) (fun v hv => hW v hv)
  have hi : W.subtype.comp b=B.comp W.subtype := by rfl
  obtain ⟨N,hN⟩ := hn
  let w : W := ⟨z,hz⟩
  have hw : w∈(b^N).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change W.subtype ((b^N) w)=0
    rw [end_pow_intertwine b B W.subtype hi N w]
    exact hN
  have hw' := Module.End.ker_pow_le_ker_pow_finrank b N hw
  have h : (B^(finrank K W)) z=0 := by
    change (B^(finrank K W)) (W.subtype w)=0
    rw [← end_pow_intertwine b B W.subtype hi (finrank K W) w,LinearMap.mem_ker.mp hw',map_zero]
  rw [← Nat.sub_add_cancel hk,pow_add,Module.End.mul_apply,h,map_zero]


/-- The nilpotent projection of any vector in the invariant suffix
is killed by at most the surviving-column-pivot dimension. -/
theorem suffix_primary_threshold (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U : Submodule K (Fin n → K))
    (hBU : ∀ z∈U,B.mulVecLin z∈U) (a : Fin n)
    (p : K[X]) (N k : ℕ) (hn : B^N*aeval B p=0)
    (hk : Fintype.card {i : coordinatePivots U // a ≤ i.val}≤k)
    (w : Fin n → K) (hwU : w∈U) (hwS : w∈chronologicalSuffix a) :
    (aeval B p*B^k)*ᵥw=0 := by
  let W := U ⊓ chronologicalSuffix (K:=K) a
  have hw : w∈W := ⟨hwU,hwS⟩
  have hW : ∀ z∈W,B.mulVecLin z∈W := fun z hz =>
    ⟨hBU z hz.1,chronologicalSuffix_lower B hB _ z hz.2⟩
  let z := (aeval B p).mulVecLin w
  have hz : z∈W := matrix_aeval_invariant B W hW p w hw
  have hpow (m : ℕ) : (B.mulVecLin^m)=(B^m).mulVecLin := by
    induction m with
    | zero => simp; rfl
    | succ m ih => rw [pow_succ,pow_succ,Matrix.mulVecLin_mul,ih]; rfl
  have hnz : (B.mulVecLin^N) z=0 := by
    rw [hpow]
    change (B^N)*ᵥ(aeval B p*ᵥw)=0
    rw [Matrix.mulVec_mulVec,hn,Matrix.zero_mulVec]
  have hh := invariant_nilpotent_threshold B.mulVecLin W hW z hz ⟨N,hnz⟩ k
    ((suffix_column_dimension a U).trans hk)
  rw [hpow] at hh
  change (B^k)*ᵥ(aeval B p*ᵥw)=0 at hh
  rw [Matrix.mulVec_mulVec] at hh
  have hc : Commute B (aeval B p) := by
    simpa only [Polynomial.aeval_X] using (Commute.all (X : K[X]) p).map (aeval B)
  rw [(hc.pow_left k).eq] at hh
  exact hh


/-- The suffix of the invariant column space pays the nilpotent
part of each first-pivot basis vector. -/
theorem suffix_pivot_primary_threshold (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (U : Submodule K (Fin n → K))
    (hBU : ∀ z∈U,B.mulVecLin z∈U) (a : coordinatePivots U)
    (p : K[X]) (N k : ℕ) (hn : B^N*aeval B p=0)
    (hk : Fintype.card {i : coordinatePivots U // a.val ≤ i.val}≤k) :
    (aeval B p*B^k)*ᵥ(reducedPivotBasis U a).val=0 :=
  suffix_primary_threshold B hB U hBU a.val p N k hn hk _
    (reducedPivotBasis U a).property (reducedPivotBasis_prefix_zero U a)

end
end RKResearch.Certified.Graded.Chronological
