module

public import RKCert.ReviewedNative.GradedSeparation
public import RKCert.ReviewedNative.ChangeCoefficients
public import RKCert.ReviewedNative.Explicit
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The stage floor for nonsingular lower-triangular Runge–Kutta methods

The Volterra commutator sends each *actual* reviewed grade-`j` column into
the homogeneous defect space two grades later. Its triangular diagonal is
`-aᵢᵢ²`, hence it embeds the whole old grade when the diagonal is nonzero.
Independent clock moments give the second summand in the rank recurrence.
No legacy tree, order adapter, sign condition, or characteristic hypothesis.
-/

namespace RKResearch.Certified.Graded
open FiniteRootedTree Module
open scoped FiniteRootedTree Matrix

section Ring

variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {A : Matrix ι ι R} {b : ι → R} {p : ℕ}

/-- The price-two Volterra commutator on reviewed stage columns. -/
def volterra (A : Matrix ι ι R) : (ι → R) →ₗ[R] (ι → R) :=
  (diag (nodes A)).comp (mat A) - (mat A).comp (diag (nodes A)) - (mat A).comp (mat A)

/-- The scaled commutator identity for an actual normalized column,
without any order or triangularity assumption. -/
theorem volterra_normTree_scaled (A : Matrix ι ι R) (t : FiniteRootedTree) :
    let d : R := ((t.order : ℕ) : R)
    (d*(d+1)) • volterra A (normTree A t) =
      (d+1) • (normTree A ((.leaf ◂ t) ◂ .leaf) - normTree A (.leaf ◂ (.leaf ◂ t))) -
      d • (normTree A (.leaf ◂ (t ◂ .leaf)) - normTree A (.leaf ◂ (.leaf ◂ t))) := by
  dsimp only
  simp only [normTree_clock, normTree_unary, order, PNat.add_coe,
    PNat.one_coe, Nat.cast_add, Nat.cast_one, map_smul, volterra, LinearMap.sub_apply,
    LinearMap.comp_apply]
  ext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- A class closed under clock and primitive extensions pays the commutator
using just two equal-order differences. Only the source factorial and the
next order need be units. -/
theorem volterra_Φ_mem_of_extensions {P : FiniteRootedTree → Prop}
    (prim : ∀ {t}, P t → P (.leaf ◂ t)) (clock : ∀ {t}, P t → P (t ◂ .leaf))
    {j : ℕ} {Z : Submodule R (ι → R)}
    (diff : ∀ {u v : FiniteRootedTree}, P u → P v → u.order = v.order →
      (u.order : ℕ) ≤ j+2+1 → normTree A u - normTree A v ∈ Z)
    {t : FiniteRootedTree} (ht : P t) (size : (t.order : ℕ) ≤ j+1)
    (unit : IsUnit ((t.factorial : ℕ) : R))
    (nextUnit : IsUnit (((t.order : ℕ)+1 : ℕ) : R)) :
    volterra A (Φ t A) ∈ Z := by
  rw [factorial, PNat.mul_coe, Nat.cast_mul] at unit
  rw [Nat.cast_add, Nat.cast_one] at nextUnit
  have hw : volterra A (normTree A t) ∈ Z := by
    apply (Z.smul_mem_iff_of_isUnit ((isUnit_of_mul_isUnit_left unit).mul nextUnit)).mp
    have identity := volterra_normTree_scaled A t
    dsimp only at identity
    rw [identity]
    refine Z.sub_mem
      (Z.smul_mem _ (diff (clock (prim ht)) (prim (prim ht)) (PNat.eq ?_) ?_))
      (Z.smul_mem _ (diff (prim (clock ht)) (prim (prim ht)) (PNat.eq ?_) ?_))
    all_goals
      simp only [order, PNat.add_coe, PNat.one_coe]
      omega
  rw [normTree, map_smul] at hw
  exact (Z.smul_mem_iff_of_isUnit (isUnit_of_mul_isUnit_right unit)).mp hw

/-- The scaled commutator is a sum of differences of *equal-order* native trees.
Its scalar factors are all units supplied by the achieved order itself. -/
theorem volterra_treeSpace (ho : HasOrder p A b) (j : ℕ) (paid : j+2 ≤ p) :
    treeSpace A j ≤ (zeroSpace A (j+2)).comap (volterra A) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t, ht, rfl⟩
  exact volterra_Φ_mem_of_extensions (A:=A) (P:=fun _ => True) (j:=j)
    (Z:=zeroSpace A (j+2)) (t:=t) (fun {_} _ => trivial) (fun {_} _ => trivial)
    (fun {u v} _ _ he hj => normDiff_mem A u v he hj) trivial ht
    (ho.factorial_isUnit t (by omega)) (ho.natCast_isUnit (n := (t.order : ℕ)+1) (by omega) (by omega))

end Ring

section Triangular

variable {R : Type*} [CommRing R] {s : ℕ} {A : Matrix (Fin s) (Fin s) R}

private theorem volterra_apply_eq_mulVec (A : Matrix (Fin s) (Fin s) R) (v : Fin s → R) :
    volterra A v =
      (Matrix.diagonal (nodes A) * A - A * Matrix.diagonal (nodes A) - A * A) *ᵥ v := by
  have hd (w : Fin s → R) : Matrix.diagonal (nodes A) *ᵥ w = diag (nodes A) w := by
    funext i
    rw [Matrix.mulVec_diagonal, diag_apply]
  simp only [volterra, LinearMap.sub_apply, LinearMap.comp_apply, mat_apply,
    Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hd]

/-- The actual Volterra operator has the same support and pivot as its matrix. -/
theorem volterra_support_pivot (ha : A.IsLowerTriangular) (i : Fin s) (v : Fin s → R)
    (hv : ∀ j, j < i → v j = 0) :
    (∀ j, j < i → volterra A v j = 0) ∧ volterra A v i = -(A i i)^2 * v i := by
  simpa only [volterra_apply_eq_mulVec] using volterraMatrix_support_pivot ha (nodes A) i v hv

end Triangular

section RankNullity
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

/-- Rank-nullity on a selected domain, with the kernel left in the
original coordinates. This is independent of invariance. -/
theorem finrank_map_add_localKer (T : V →ₗ[K] V) (W : Submodule K V) :
    finrank K (W.map T) + finrank K (W ⊓ T.ker : Submodule K V) = finrank K W := by
  let f := T.comp W.subtype
  have hr : f.range = W.map T := by
    dsimp only [f]
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : f.ker.map W.subtype = W ⊓ T.ker := by
    dsimp only [f]
    rw [LinearMap.ker_comp,Submodule.map_comap_subtype]
  have hd := f.finrank_range_add_finrank_ker
  rw [hr] at hd
  rw [← hk,Submodule.finrank_map_subtype_eq]
  exact hd

end RankNullity

section Field

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

theorem volterra_pivot (ha : A.IsLowerTriangular) (i : Fin s) (v : Fin s → K)
    (hv : ∀ j, j < i → v j = 0) : volterra A v i = -(A i i)^2 * v i :=
  (volterra_support_pivot ha i v hv).2

/-- The zero diagonals in a selected original-stage set. -/
noncomputable def zeroDiagonalSites (A : Matrix (Fin s) (Fin s) K) (S : Finset (Fin s)) :
    Finset (Fin s) := by
  classical
  exact S.filter (fun i => A i i = 0)

theorem mem_zeroDiagonalSites_iff {S : Finset (Fin s)} {i : Fin s} :
    i ∈ zeroDiagonalSites A S ↔ i ∈ S ∧ A i i = 0 := by
  classical
  exact Finset.mem_filter

/-- A Volterra kernel vector is determined by its zero-diagonal reads. -/
theorem volterra_eq_zero_of_zeroDiagonal (ha : A.IsLowerTriangular) {v : Fin s → K}
    (hv : volterra A v = 0) (hz : ∀ i, A i i = 0 → v i = 0) : v = 0 := by
  ext i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    by_cases hi : A i i = 0
    · exact hz i hi
    · have z := congrFun hv i
      rw [volterra_pivot ha i v ih] at z
      simpa [hi] using z

/-- The physical zero-diagonal coordinates bound the global nullity. -/
theorem volterra_finrank_ker_le_zeroDiagonalSites (ha : A.IsLowerTriangular) :
    finrank K (volterra A).ker ≤ (zeroDiagonalSites A Finset.univ).card := by
  let V := (volterra A).ker
  let S := zeroDiagonalSites A Finset.univ
  let f : V →ₗ[K] (S → K) :=
    (LinearMap.pi (fun i : S => LinearMap.proj i.val)).comp V.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply Subtype.ext
    have hk : volterra A (v : Fin s → K) = 0 := v.property
    refine volterra_eq_zero_of_zeroDiagonal ha hk ?_
    intro i hi
    let j : S := ⟨i,mem_zeroDiagonalSites_iff.mpr ⟨Finset.mem_univ i,hi⟩⟩
    exact congrFun hv j
  simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hf

/-- The diagonal entries may differ. -/
theorem volterra_injective (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) :
    Function.Injective (volterra A) :=
  (injective_iff_map_eq_zero _).mpr fun _ hv =>
    volterra_eq_zero_of_zeroDiagonal ha hv (fun i hi => (hn i hi).elim)

/-- Paid separated clocks are added to the image after debiting the
kernel bound on the same domain. Use the exact nullity when it is known. -/
theorem volterra_rank_step_of_separation {z q : ℕ} {F Z E : Submodule K (Fin s → K)}
    (kernel : finrank K (volterra A).ker ≤ z)
    (image : F ≤ Z.comap (volterra A))
    (sep : ∀ a, coeffEval A q a ∈ Z → a = 0)
    (inside : (coeffEval A q).range ⊔ Z ≤ E) :
    q+1+(finrank K F-z) ≤ finrank K E := by
  have rank := finrank_map_add_localKer (volterra A) F
  have loss := (Submodule.finrank_mono (inf_le_right :
    F ⊓ (volterra A).ker ≤ (volterra A).ker)).trans kernel
  have low := Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr image)
  have high := Submodule.finrank_mono inside
  rw [finrank_range_sup_eq_of_separation (coeffEval A q) Z sep] at high
  omega

/-- Count the old columns through the injective commutator and adjoin
the separated clock columns. No equality of the containing spaces is needed. -/
theorem nonsingular_rank_step_of_separation (ha : A.IsLowerTriangular)
    (hn : ∀ i, A i i ≠ 0) {q : ℕ} {F Z E : Submodule K (Fin s → K)}
    (image : F ≤ Z.comap (volterra A))
    (sep : ∀ a, coeffEval A q a ∈ Z → a = 0)
    (inside : (coeffEval A q).range ⊔ Z ≤ E) :
    q+1+finrank K F ≤ finrank K E := by
  have hk : finrank K (volterra A).ker ≤ 0 := by
    rw [LinearMap.ker_eq_bot.mpr (volterra_injective ha hn),finrank_bot]
  simpa only [Nat.sub_zero] using volterra_rank_step_of_separation hk image sep inside

/-- Paid clock columns and the commutator image are independent inside the native grade. -/
theorem nonsingular_rank_step (ho : HasOrder p A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i, A i i ≠ 0) (j q : ℕ) (grade : q ≤ j+2) (paid : q+j+3 ≤ p) :
    q+1+finrank K (treeSpace A j) ≤ finrank K (treeSpace A (j+2)) := by
  refine nonsingular_rank_step_of_separation ha hn (q:=q)
    (volterra_treeSpace ho j (by omega))
    (coeff_defect_separated_paid ho (q:=q) (j:=j+2) (by omega) (by omega)) ?_
  apply sup_le _ (zeroSpace_le_treeSpace A _)
  rintro _ ⟨a,rfl⟩
  exact treeSpace_mono A grade (coeffEval_mem_treeSpace A q a)

private theorem nonsingular_rank_base (ho : HasOrder p A b) {a q : ℕ}
    (grade : q ≤ a) (paid : q+a+1 ≤ p) : q+1 ≤ finrank K (treeSpace A a) := by
  have eq := treeSpace_rank_eq_of_separation ho (q := q) (by omega) (coeff_separated ho (by omega))
  have mono := Submodule.finrank_mono (treeSpace_mono A grade)
  omega

/-- Sum the independent clock packets on one parity of grades, up to grade `a`. -/
def parityCensus (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => min 1 (p-2) + 1
  | a+2 => min (a+2) (p-1-(a+2)) + 1 + parityCensus p a

theorem parityCensus_le_finrank (ho : HasOrder p A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i, A i i ≠ 0) :
    ∀ a, a+1 ≤ p → parityCensus p a ≤ finrank K (treeSpace A a)
  | 0, hp => nonsingular_rank_base ho (q := 0) (by decide) hp
  | 1, hp => nonsingular_rank_base ho (Nat.min_le_left ..) (by omega)
  | a+2, hp => by
    have ih := parityCensus_le_finrank ho ha hn a (by omega)
    let q := min (a+2) (p-1-(a+2))
    have step := nonsingular_rank_step ho ha hn a q (Nat.min_le_left ..) (by dsimp [q]; omega)
    change q+1+parityCensus p a ≤ _
    omega

/-- Attaining the census at a paid grade forces every earlier rank on
the same parity to attain its census. -/
theorem finrank_eq_of_tight_parity_end (ho : HasOrder p A b)
    (ha : A.IsLowerTriangular) (hn : ∀ i, A i i ≠ 0) {j m : ℕ}
    (paid : j+2*m+1 ≤ p)
    (cap : finrank K (treeSpace A (j+2*m)) ≤ parityCensus p (j+2*m)) :
    finrank K (treeSpace A j) = parityCensus p j := by
  induction m with
  | zero =>
    exact le_antisymm cap (parityCensus_le_finrank ho ha hn j paid)
  | succ m ih =>
    let a := j+2*m
    have idx : j+2*(m+1) = a+2 := by dsimp [a]; omega
    change j+2*(m+1)+1 ≤ p at paid
    change finrank K (treeSpace A (j+2*(m+1))) ≤ parityCensus p (j+2*(m+1)) at cap
    rw [idx] at paid cap
    let q := min (a+2) (p-1-(a+2))
    have hq : q ≤ p-1-(a+2) := Nat.min_le_right _ _
    have step := nonsingular_rank_step ho ha hn a q (Nat.min_le_left _ _) (by omega)
    change finrank K (treeSpace A (a+2)) ≤ q+1+parityCensus p a at cap
    exact ih (show a+1 ≤ p from by omega)
      (show finrank K (treeSpace A a) ≤ parityCensus p a from by omega)

/-- The larger of the two parity counts, valid at every positive order. -/
def nonsingularStageFloor (p : ℕ) : ℕ :=
  max (parityCensus p (p-1)) (parityCensus p (p-2))

/-- Width of an affordable full shifted clock block. -/
abbrev paidMaskWidth (m r : ℕ) := min r (m-1-r)+1

/-- Grade-by-grade lower rank under a uniform upper bound on the
kernel intersection. Natural subtraction is the exact clipping. -/
def localNullityCensus (m z : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => min 1 (m-2)+1
  | r+2 => paidMaskWidth m (r+2) + (localNullityCensus m z r-z)

/-- Closed optimized uniform loss bound, at positive effective m. -/
def localNullityCutFloor (m z : ℕ) : ℕ :=
  if 2*z < m then z+nonsingularStageFloor (m-2*z) else (m+1)/2

theorem localNullityCutFloor_zero {m : ℕ} (hm : 0 < m) :
    localNullityCutFloor m 0 = nonsingularStageFloor m := by
  simp [localNullityCutFloor,hm]

private theorem width_le_localNullityCensus (m z r : ℕ) :
    paidMaskWidth m r ≤ localNullityCensus m z r := by
  cases r with
  | zero => simp only [paidMaskWidth,Nat.zero_min,zero_add,localNullityCensus,le_rfl]
  | succ r =>
    cases r with
    | zero =>
      change min 1 (m-1-1)+1 ≤ min 1 (m-2)+1
      rw [show m-1-1 = m-2 by omega]
    | succ r =>
      change paidMaskWidth m (r+2) ≤
        paidMaskWidth m (r+2) + (localNullityCensus m z r-z)
      omega

private theorem maskWidth_shift (m z r : ℕ) (hr : r+1 ≤ m-2*z) :
    paidMaskWidth m (r+z) = z+paidMaskWidth (m-2*z) r := by
  change min (r+z) (m-1-(r+z))+1 = z+(min r (m-2*z-1-r)+1)
  omega

private theorem localNullityCensus_inner (m z : ℕ) :
    ∀ r, r+1 ≤ m-2*z →
      z+parityCensus (m-2*z) r ≤ localNullityCensus m z (r+z)
  | 0, hr => by
      have h := width_le_localNullityCensus m z (0+z)
      rw [maskWidth_shift m z 0 hr] at h
      simpa only [paidMaskWidth,Nat.zero_min,zero_add,parityCensus] using h
  | 1, hr => by
      have h := width_le_localNullityCensus m z (1+z)
      rw [maskWidth_shift m z 1 hr] at h
      have he : m-2*z-1-1 = m-2*z-2 := by omega
      simpa only [paidMaskWidth,he,parityCensus] using h
  | r+2, hr => by
      have h := localNullityCensus_inner m z r (by omega)
      rw [show r+2+z = (r+z)+2 by omega,localNullityCensus,
        show (r+z)+2 = r+2+z by omega,maskWidth_shift m z (r+2) hr]
      have he : parityCensus (m-2*z) (r+2) =
        paidMaskWidth (m-2*z) (r+2)+parityCensus (m-2*z) r := rfl
      omega

/-- The common arithmetic count for both masked and unmasked Volterra packets. -/
theorem localNullityCutFloor_of_census {m z N : ℕ} (hm : 0 < m)
    (count : ∀ r, r+1 ≤ m → localNullityCensus m z r ≤ N) :
    localNullityCutFloor m z ≤ N := by
  by_cases hcut : 2*z < m
  · let u := m-2*z
    have hu : 0 < u := by dsimp [u]; omega
    have h₁ := (localNullityCensus_inner m z (u-1) (by omega)).trans
      (count (u-1+z) (by dsimp [u]; omega))
    have h₂ := (localNullityCensus_inner m z (u-2) (by omega)).trans
      (count (u-2+z) (by dsimp [u]; omega))
    rw [localNullityCutFloor,ite_eq_left hcut]
    change z + max (parityCensus u (u-1)) (parityCensus u (u-2)) ≤ _
    rcases le_total (parityCensus u (u-2)) (parityCensus u (u-1)) with hh | hh
    · rw [max_eq_left hh]
      exact h₁
    · rw [max_eq_right hh]
      exact h₂
  · let j := (m-1)/2
    have hJ := (width_le_localNullityCensus m z j).trans (count j (by dsimp [j]; omega))
    rw [localNullityCutFloor,ite_eq_right hcut]
    change min j (m-1-j)+1 ≤ _ at hJ
    dsimp [j] at hJ
    omega

theorem nonsingular_stageFloor_field (ho : HasOrder p A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i, A i i ≠ 0) (hp : 0 < p) : nonsingularStageFloor p ≤ s := by
  have count (a : ℕ) (paid : a+1 ≤ p) : parityCensus p a ≤ s := by
    have z := (parityCensus_le_finrank ho ha hn a paid).trans (Submodule.finrank_le _)
    simpa only [Module.finrank_fin_fun] using z
  exact max_le (count _ (by omega)) (count _ (by omega))

end Field
end RKResearch.Certified.Graded

namespace RKResearch

open Certified.Graded

variable {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}

/-- Every individual unit survives passage to the chosen residue field. -/
theorem HasOrder.nonsingular_stageFloor (ho : HasOrder p A b) (ha : A.IsLowerTriangular)
    (hu : ∀ i, IsUnit (A i i)) (hp : 0 < p) : nonsingularStageFloor p ≤ s :=
  ho.unit_diagonal_of_all_fields ha hu (fun _ _ _ _ ht hn h => nonsingular_stageFloor_field h ht hn hp)

/-- Fifth order already needs five stages when *all* diagonal entries are units.
They need not coincide; there are no conditions on the weights. -/
theorem HasOrder.nonsingular_order_five_stages (ho : HasOrder 5 A b) (ha : A.IsLowerTriangular)
    (hu : ∀ i, IsUnit (A i i)) : 5 ≤ s := by
  exact ho.nonsingular_stageFloor ha hu (by decide)

/-- Even a shared nonunit (possibly zero or nilpotent) is covered at order five:
its image in a residue field is either zero (explicit) or a unit (nonsingular).
This deliberately does *not* replace arbitrary nonconstant nonzero ring entries by units. -/
theorem HasOrder.common_diagonal_order_five_stages (ho : HasOrder 5 A b)
    (ha : A.IsLowerTriangular) {γ : R} (hc : ∀ i, A i i = γ) : 5 ≤ s := by
  refine ho.of_all_field_images ?_
  intro K _ f hf
  have ht := ha.map f
  by_cases hz : f γ = 0
  · apply Certified.explicit_order_le_stages (b := f ∘ b) _ hf
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | lt
    · change f (A i i) = 0
      rwa [hc i]
    · exact ht lt
  · exact nonsingular_stageFloor_field hf ht (fun i => by change f (A i i) ≠ 0; rwa [hc i]) (by decide)

end RKResearch

