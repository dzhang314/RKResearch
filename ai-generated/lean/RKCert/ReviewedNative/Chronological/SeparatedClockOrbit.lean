module

public import RKCert.ReviewedNative.Chronological.ResidualPivotDecomposition
import Mathlib.Tactic.Abel

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological

open Module
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The first n powers of a clock operator applied to a single vector. -/
def clockOrbitPrefix (X : End K E) (w : E) (n : ℕ) : Submodule K E :=
  Submodule.span K {z | ∃ k<n, z = (X^k) w}

theorem clockOrbitPrefix_mono (X : End K E) (w : E) {m n : ℕ} (h : m≤n) :
    clockOrbitPrefix X w m ≤ clockOrbitPrefix X w n := by
  apply Submodule.span_mono
  rintro z ⟨k,hk,he⟩
  exact ⟨k,hk.trans_le h,he⟩

theorem clockOrbitPrefix_zero (X : End K E) (w : E) :
    clockOrbitPrefix X w 0=⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,_⟩
  omega

theorem clockOrbitPrefix_power_mem (X : End K E) (w : E) {k n : ℕ} (h : k<n) :
    (X^k) w∈clockOrbitPrefix X w n :=
  Submodule.subset_span ⟨k,h,rfl⟩

theorem clockOrbitPrefix_clock (X : End K E) (w : E) (n : ℕ)
    (z : E) (hz : z∈clockOrbitPrefix X w n) :
    X z∈clockOrbitPrefix X w (n+1) := by
  apply (show clockOrbitPrefix X w n ≤ (clockOrbitPrefix X w (n+1)).comap X from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  change X ((X^k) w)∈clockOrbitPrefix X w (n+1)
  rw [← End.mul_apply, ← pow_succ']
  exact clockOrbitPrefix_power_mem X w (by omega)

/-- A commutator residual of the indicated one-dimensional range
on the clock orbit makes B-beta I lower the clock degree by one. -/
theorem clockOrbit_shift_drop (X B Q : End K E) (w : E) (β : K)
    (hcomm : B*X=X*B-B^2-Q) (heig : B w=β • w)
    (hQ : ∀ k : ℕ, Q ((X^k) w)∈clockOrbitPrefix X w 1) :
    ∀ k : ℕ, (B-β • (LinearMap.id : End K E)) ((X^k) w)∈clockOrbitPrefix X w k := by
  intro k
  induction k using Nat.strong_induction_on
  rename_i k ih
  cases k with
  | zero => simpa [heig]
  | succ k =>
    have hInv : ∀ z∈clockOrbitPrefix X w (k+1), B z∈clockOrbitPrefix X w (k+1) := by
      intro z hz
      apply (show clockOrbitPrefix X w (k+1) ≤ (clockOrbitPrefix X w (k+1)).comap B from ?_) hz
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      have hh := clockOrbitPrefix_mono X w (show j≤k+1 by omega) (ih j hj)
      change B ((X^j) w)-β • (X^j) w∈clockOrbitPrefix X w (k+1) at hh
      have hpow := clockOrbitPrefix_power_mem X w hj
      change B ((X^j) w)∈clockOrbitPrefix X w (k+1)
      simpa only [sub_add_cancel] using
        (clockOrbitPrefix X w (k+1)).add_mem hh ((clockOrbitPrefix X w (k+1)).smul_mem β hpow)
    have hshift := clockOrbitPrefix_clock X w k _ (ih k (by omega))
    change X (B ((X^k) w)-β • (X^k) w)∈clockOrbitPrefix X w (k+1) at hshift
    have hBB := hInv _ (hInv _ (clockOrbitPrefix_power_mem X w (show k<k+1 by omega)))
    have hq := clockOrbitPrefix_mono X w (show 1≤k+1 by omega) (hQ k)
    have h := LinearMap.congr_fun hcomm ((X^k) w)
    simp only [End.mul_apply, pow_two, LinearMap.sub_apply] at h
    rw [pow_succ', End.mul_apply]
    change B (X ((X^k) w))-β • X ((X^k) w)∈clockOrbitPrefix X w (k+1)
    rw [h]
    rw [map_sub,map_smul] at hshift
    have hc := (clockOrbitPrefix X w (k+1)).sub_mem
      ((clockOrbitPrefix X w (k+1)).sub_mem hshift hBB) hq
    convert hc using 1 <;> abel

/-- The shifted operator maps the nth prefix into the previous one. -/
theorem clockOrbit_shift_prefix (X B Q : End K E) (w : E) (β : K)
    (hcomm : B*X=X*B-B^2-Q) (heig : B w=β • w)
    (hQ : ∀ k : ℕ, Q ((X^k) w)∈clockOrbitPrefix X w 1)
    (n : ℕ) (z : E) (hz : z∈clockOrbitPrefix X w (n+1)) :
    (B-β • (LinearMap.id : End K E)) z∈clockOrbitPrefix X w n := by
  apply (show clockOrbitPrefix X w (n+1) ≤
    (clockOrbitPrefix X w n).comap (B-β • (LinearMap.id : End K E)) from ?_) hz
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  exact clockOrbitPrefix_mono X w (show j≤n by omega)
    (clockOrbit_shift_drop X B Q w β hcomm heig hQ j)

/-- A finite prefix is annihilated by the corresponding power of
the shifted operator. -/
theorem clockOrbit_shift_pow_zero (X B Q : End K E) (w : E) (β : K)
    (hcomm : B*X=X*B-B^2-Q) (heig : B w=β • w)
    (hQ : ∀ k : ℕ, Q ((X^k) w)∈clockOrbitPrefix X w 1)
    (n : ℕ) (z : E) (hz : z∈clockOrbitPrefix X w n) :
    ((B-β • (LinearMap.id : End K E))^n) z=0 := by
  induction n generalizing z with
  | zero => rw [clockOrbitPrefix_zero] at hz; simpa using hz
  | succ n ih =>
    rw [pow_succ, End.mul_apply]
    exact ih _ (clockOrbit_shift_prefix X B Q w β hcomm heig hQ n z hz)

def clockOrbit (X : End K E) (w : E) : Submodule K E :=
  ⨆ n, clockOrbitPrefix X w n

theorem clockOrbit_mem (X : End K E) (w z : E) :
    z∈clockOrbit X w ↔ ∃ n, z∈clockOrbitPrefix X w n := by
  apply Submodule.mem_iSup_of_directed
  intro a b
  exact ⟨max a b, clockOrbitPrefix_mono X w (le_max_left a b),
      clockOrbitPrefix_mono X w (le_max_right a b)⟩

theorem clockOrbit_clock_invariant (X : End K E) (w z : E) (hz : z∈clockOrbit X w) :
    X z∈clockOrbit X w := by
  obtain ⟨n,hn⟩ := (clockOrbit_mem X w z).mp hz
  exact (clockOrbit_mem X w _).mpr ⟨n+1,clockOrbitPrefix_clock X w n z hn⟩

theorem clockOrbit_primitive_invariant (X B Q : End K E) (w : E) (β : K)
    (hcomm : B*X=X*B-B^2-Q) (heig : B w=β • w)
    (hQ : ∀ k : ℕ, Q ((X^k) w)∈clockOrbitPrefix X w 1)
    (z : E) (hz : z∈clockOrbit X w) : B z∈clockOrbit X w := by
  obtain ⟨n,hn⟩ := (clockOrbit_mem X w z).mp hz
  cases n with
  | zero =>
    rw [clockOrbitPrefix_zero,Submodule.mem_bot] at hn
    simp [hn]
  | succ n =>
    have h := clockOrbit_shift_prefix X B Q w β hcomm heig hQ n z hn
    change B z-β • z∈clockOrbitPrefix X w n at h
    have hh := clockOrbitPrefix_mono X w (show n≤n+1 by omega) h
    apply (clockOrbit_mem X w _).mpr
    exact ⟨n+1,by simpa only [sub_add_cancel] using
      (clockOrbitPrefix X w (n+1)).add_mem hh ((clockOrbitPrefix X w (n+1)).smul_mem β hn)⟩

/-- For a nonzero pivot diagonal, B has zero kernel on the entire
clock orbit (and is invertible there in finite dimension). -/
theorem clockOrbit_primitive_kernel_zero (X B Q : End K E) (w : E) (β : K)
    (hcomm : B*X=X*B-B^2-Q) (heig : B w=β • w) (hβ : β≠0)
    (hQ : ∀ k : ℕ, Q ((X^k) w)∈clockOrbitPrefix X w 1)
    (z : E) (hz : z∈clockOrbit X w) (hBz : B z=0) : z=0 := by
  obtain ⟨n,hn⟩ := (clockOrbit_mem X w z).mp hz
  have he (j : ℕ) : ((B-β • (LinearMap.id : End K E))^j) z=(-β)^j • z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',End.mul_apply,ih,map_smul]
      change (-β)^j • (B z-β • z)=(-β)^(j+1) • z
      rw [hBz,zero_sub,← neg_smul,smul_smul,pow_succ]
  have h := clockOrbit_shift_pow_zero X B Q w β hcomm heig hQ n z hn
  rw [he] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hβ))

/-- At a zero pivot diagonal it is enough for the residual to
annihilate the orbit; B annihilates it as well. -/
theorem clockOrbit_zero_primitive (X B Q : End K E) (w : E)
    (hcomm : B*X=X*B-B^2-Q) (heig : B w=0)
    (hQ : ∀ k : ℕ, Q ((X^k) w)=0)
    (z : E) (hz : z∈clockOrbit X w) : B z=0 := by
  have h (k : ℕ) : B ((X^k) w)=0 := by
    induction k with
    | zero => simpa
    | succ k ih =>
      have hh := LinearMap.congr_fun hcomm ((X^k) w)
      simp only [End.mul_apply,pow_two,LinearMap.sub_apply,ih,hQ k,map_zero,sub_zero] at hh
      rw [pow_succ',End.mul_apply,hh]
  obtain ⟨n,hn⟩ := (clockOrbit_mem X w z).mp hz
  apply LinearMap.mem_ker.mp
  apply (show clockOrbitPrefix X w n≤B.ker from ?_) hn
  apply Submodule.span_le.mpr
  rintro _ ⟨k,hk,rfl⟩
  exact LinearMap.mem_ker.mpr (h k)

open Matrix
open scoped Classical
noncomputable section

variable {n : ℕ}

/-- Vectors supported on the chronology starting at a specified label. -/
def chronologicalSuffix (a : Fin n) : Submodule K (Fin n → K) where
  carrier := {v | ∀ i<a, v i=0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i hi
    change u i+v i=0
    rw [hu i hi,hv i hi,add_zero]
  smul_mem' := by
    intro c v hv i hi
    change c*v i=0
    rw [hv i hi,mul_zero]

theorem chronologicalSuffix_lower (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (a : Fin n) (v : Fin n → K)
    (hv : v ∈ chronologicalSuffix a) : B.mulVecLin v ∈ chronologicalSuffix a := by
  intro i hi
  change ∑ j, B i j*v j=0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j<a
  · rw [hv j hj,mul_zero]
  · rw [hB (hi.trans_le (le_of_not_gt hj)),zero_mul]

theorem chronologicalSuffix_boundary (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular) (a : Fin n) (v : Fin n → K)
    (hv : v∈chronologicalSuffix a) :
    (B.mulVecLin v) a=B a a*v a := by
  change ∑ j, B a j*v j=B a a*v a
  apply Finset.sum_eq_single a
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · rw [hv j h,mul_zero]
    · rw [hB h,zero_mul]
  · simp

theorem last_pivot_suffix_scalar (U : Submodule K (Fin n → K))
    (a : coordinatePivots U) (ha : ∀ i : coordinatePivots U, i.val≤a.val)
    (v : U) (hv : v.val∈chronologicalSuffix a.val) :
    v.val = v.val a.val • (reducedPivotBasis U a).val := by
  have he : v=v.val a.val • reducedPivotBasis U a := by
    apply (pivotCoordinates U).injective
    funext i
    simp only [pivotCoordinates_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
    rw [reducedPivotBasis_read]
    by_cases h : a=i
    · subst i; simp
    · have hlt : i.val<a.val := lt_of_le_of_ne (ha i) (fun he => h (Subtype.ext he.symm))
      rw [if_neg h,mul_zero]
      exact hv i.val hlt
  exact congrArg Subtype.val he

/-- If every last pivot of V is earlier, the entire coordinate
suffix annihilates the invariant row space. -/
theorem chronologicalSuffix_annihilates (V : Submodule K (Dual K (Fin n → K)))
    (a : Fin n) (hV : ∀ j : reverseRowPivots V, j.val.rev<a)
    (v : Fin n → K) (hv : v∈chronologicalSuffix a) :
    v∈V.dualCoannihilator := by
  apply (Submodule.mem_dualCoannihilator v).mpr
  intro f hf
  let l : V := ⟨f,hf⟩
  have hb (j : reverseRowPivots V) : (reverseRowBasis V j).val v=0 := by
    have hs := (Pi.basisFun K (Fin n)).sum_repr v
    have hh := congrArg (fun z => (reverseRowBasis V j).val z) hs
    rw [map_sum] at hh
    rw [← hh]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,Pi.basisFun_repr,Pi.basisFun_apply]
    by_cases hi : i<a
    · rw [hv i hi,zero_smul]
    · rw [reverseRowBasis_suffix_zero V j i ((hV j).trans_le (le_of_not_gt hi)),smul_zero]
  have hh := congrArg (fun z : V => z.val v) ((reverseRowBasis V).sum_repr l)
  change ((∑ j, ((reverseRowBasis V).repr l) j • reverseRowBasis V j).val) v=f v at hh
  rw [← hh]
  simp only [Submodule.coe_sum,LinearMap.sum_apply,Submodule.coe_smul,LinearMap.smul_apply,hb,smul_zero,Finset.sum_const_zero]

/-- On a separated final column-pivot suffix, the primitive acts
on the last pivot vector by its physical diagonal, and its residual
maps every suffix vector into the last pivot line. At a zero
diagonal the residual is identically zero there. -/
theorem separated_last_pivot_data
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (a : coordinatePivots U) (ha : ∀ i : coordinatePivots U, i.val≤a.val)
    (hV : ∀ j : reverseRowPivots V, j.val.rev<a.val)
    (hBU : ∀ v∈U, B.mulVecLin v∈U)
    (hQ : ∀ v∈V.dualCoannihilator, (diagonal x*B-B*diagonal x-B^2).mulVecLin v∈U) :
    let w := (reducedPivotBasis U a).val
    let Q := diagonal x*B-B*diagonal x-B^2
    B.mulVecLin w=B a.val a.val • w ∧
    (∀ v∈chronologicalSuffix a.val, Q.mulVecLin v = (Q.mulVecLin v) a.val • w) ∧
    (B a.val a.val=0 → ∀ v∈chronologicalSuffix a.val, Q.mulVecLin v=0) := by
  intro w Q
  have hw : w∈chronologicalSuffix a.val := fun i hi => reducedPivotBasis_prefix_zero U a i hi
  have hwa : w a.val=1 := by simp [w,reducedPivotBasis_read]
  have hX : (diagonal x).IsLowerTriangular := Matrix.blockTriangular_diagonal _
  have hQl : Q.IsLowerTriangular := ((hX.mul hB).sub (hB.mul hX)).sub (hB.pow 2)
  have hscalar (v : Fin n → K) (hv : v∈chronologicalSuffix a.val) :
      Q.mulVecLin v=(Q.mulVecLin v) a.val • w :=
    last_pivot_suffix_scalar U a ha
      ⟨Q.mulVecLin v,hQ v (chronologicalSuffix_annihilates V a.val hV v hv)⟩
      (chronologicalSuffix_lower Q hQl a.val v hv)
  refine ⟨?_,hscalar,?_⟩
  · calc
      B.mulVecLin w=(B.mulVecLin w) a.val • w :=
        last_pivot_suffix_scalar U a ha
          ⟨B.mulVecLin w,hBU w (reducedPivotBasis U a).property⟩
          (chronologicalSuffix_lower B hB a.val w hw)
      _=B a.val a.val • w := by rw [chronologicalSuffix_boundary B hB a.val w hw,hwa,mul_one]
  · intro hzero v hv
    rw [hscalar v hv,chronologicalSuffix_boundary Q hQl a.val v hv]
    have hdiag : Q a.val a.val=0 := by
      change (diagonal x*B-B*diagonal x-B^2) a.val a.val=0
      rw [RKResearch.Certified.lower_residual_diag x B hB,hzero]
      simp
    rw [hdiag,zero_mul,zero_smul]

/-- The actual clock hull from the separated last-pivot case is
contained in the row annihilator, invariant under both X and B,
and B has either zero action or zero kernel on it. -/
theorem separated_last_pivot_hull
    (x : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hB : B.IsLowerTriangular)
    (U : Submodule K (Fin n → K)) (V : Submodule K (Dual K (Fin n → K)))
    (a : coordinatePivots U) (ha : ∀ i : coordinatePivots U, i.val≤a.val)
    (hV : ∀ j : reverseRowPivots V, j.val.rev<a.val)
    (hBU : ∀ v∈U, B.mulVecLin v∈U)
    (hQ : ∀ v∈V.dualCoannihilator, (diagonal x*B-B*diagonal x-B^2).mulVecLin v∈U) :
    let X := (diagonal x).mulVecLin
    let W := clockOrbit X (reducedPivotBasis U a).val
    (reducedPivotBasis U a).val∈W ∧ W≤V.dualCoannihilator ∧
    (∀ v∈W,X v∈W) ∧ (∀ v∈W,B.mulVecLin v∈W) ∧
    (B a.val a.val=0 → ∀ v∈W,B.mulVecLin v=0) ∧
    (B a.val a.val≠0 → ∀ v∈W,B.mulVecLin v=0 → v=0) := by
  intro X W
  let w := (reducedPivotBasis U a).val
  let β := B a.val a.val
  let Q := (diagonal x*B-B*diagonal x-B^2).mulVecLin
  have hw : w∈chronologicalSuffix a.val := fun i hi => reducedPivotBasis_prefix_zero U a i hi
  have hX : (diagonal x).IsLowerTriangular := Matrix.blockTriangular_diagonal _
  have hpow (k : ℕ) : (X^k) w∈chronologicalSuffix a.val := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ',End.mul_apply]
      exact chronologicalSuffix_lower (diagonal x) hX a.val _ ih
  have hpre (m : ℕ) : clockOrbitPrefix X w m≤chronologicalSuffix a.val := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    exact hpow k
  have hW : W≤chronologicalSuffix a.val := by
    intro v hv
    obtain ⟨m,hm⟩ := (clockOrbit_mem X w v).mp hv
    exact hpre m hm
  have hc : B.mulVecLin*X=X*B.mulVecLin-B.mulVecLin^2-Q := by
    apply LinearMap.ext
    intro v
    funext i
    change (B *ᵥ (diagonal x *ᵥ v)) i =
      (diagonal x *ᵥ (B *ᵥ v)) i-(B *ᵥ (B *ᵥ v)) i-
        ((diagonal x*B-B*diagonal x-B^2)*ᵥv) i
    simp only [Matrix.mulVec_mulVec, Matrix.sub_mulVec,Pi.sub_apply,pow_two]
    abel
  obtain ⟨heig,hs,hzero⟩ := separated_last_pivot_data x B hB U V a ha hV hBU hQ
  have hq (k : ℕ) : Q ((X^k) w)∈clockOrbitPrefix X w 1 := by
    have h := hs _ (hpow k)
    change Q ((X^k) w)=(Q ((X^k) w)) a.val • w at h
    rw [h]
    apply Submodule.smul_mem
    simpa using clockOrbitPrefix_power_mem X w (k:=0) (n:=1) (by omega)
  refine ⟨?_,?_,clockOrbit_clock_invariant X w,
    clockOrbit_primitive_invariant X B.mulVecLin Q w β hc heig hq,?_,?_⟩
  · apply (clockOrbit_mem X w _).mpr
    exact ⟨1,by simpa using clockOrbitPrefix_power_mem X w (k:=0) (n:=1) (by omega)⟩
  · intro v hv
    exact chronologicalSuffix_annihilates V a.val hV v (hW hv)
  · intro hz v hv
    have he : B.mulVecLin w=0 := by rw [heig,hz,zero_smul]
    exact clockOrbit_zero_primitive X B.mulVecLin Q w hc he
      (fun k => hzero hz _ (hpow k)) v hv
  · intro hz
    exact clockOrbit_primitive_kernel_zero X B.mulVecLin Q w β hc heig hz hq

end
end RKResearch.Certified.Graded.Chronological
