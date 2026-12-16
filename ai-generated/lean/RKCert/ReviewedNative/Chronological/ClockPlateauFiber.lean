module

public import RKCert.ReviewedNative.Chronological.AnchoredFlag
public import RKCert.ReviewedNative.Chronological.ClockFlag

import RKCert.ReviewedNative.ClockBlockDetection
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

public section

/-! # Primitive kernel and image on a chronological clock plateau -/
namespace RKResearch.Certified.Graded.Chronological

open Module RKCert.Endpoint
open scoped Classical BigOperators Matrix

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

local notation "E" => Fin n → K
local notation "G" => ι → K

/-- A subspace inside a fiber whose rows are killed and reached from
that same fiber accounts for twice its dimension by rank-nullity. -/
private theorem two_finrank_le_of_kernel_and_fiber_image
    {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (D : F →ₗ[K] F) (U H : Submodule K F)
    (fiber : U ≤ H) (kill : U ≤ D.ker) (image : U ≤ H.map D) :
    2*finrank K U ≤ finrank K H := by
  have d := finrank_sup_map_add_inf_comap H (⊥ : Submodule K F) D
  rw [sup_bot_eq,finrank_bot,add_zero] at d
  change finrank K (H.map D)+finrank K (H ⊓ D.ker : Submodule K F) = finrank K H at d
  have a := Submodule.finrank_mono image
  have b := Submodule.finrank_mono (le_inf fiber kill)
  omega

/-- Restrict a flat chronological row flag to a primitive block.
On each clock fiber the projected new rows are killed by the block
and reached from that very fiber. The primitive itself need not
preserve fibers. The block-factor assumption is used only on the
transported prefix, not on all ambient rows. -/
private theorem rowFlag_plateau_restrict_fiber
    (x : E) (y : G) (T B : E →ₗ[K] E) (D : G →ₗ[K] G) (ρ : E →ₗ[K] G)
    (P Q L Y : Submodule K E) (pq : P ≤ Q)
    (p : ∀ v ∈ P, x*v ∈ P) (q : ∀ v ∈ Q, x*v ∈ Q)
    (inc : P ⊓ Q.comap T ≤ L) (flat : L ≤ P ⊓ Q.comap T ⊔ Y)
    (step : ∀ v ∈ L, v ∈ Y → x*v ∈ L ∧ T (x*v)=x*T v-v)
    (recover : ∀ v ∈ Y, B (T v)=v) (tri : ∀ v∈Q, B v ∈ P)
    (zero : ∀ v∈P, ρ v=0)
    (factor : ∀ v∈Q ⊔ L.map T, ρ (B v)=D (ρ v))
    (mask : ∀ t v j, ρ (blockMask x t v) j = if y j=t then ρ v j else 0)
    (t : K) :
    let H := (LinearMap.mulLeft K y - t • LinearMap.id : G →ₗ[K] G).ker
    ((L ⊓ P).map T ⊔ Q).map ρ ≤ D.ker ∧
      ((L ⊔ P).map ρ ⊓ H : Submodule K G) ≤
      (H ⊓ (Q ⊔ L.map T).map ρ).map D ⊓ D.ker := by
  classical
  dsimp only
  let H := (LinearMap.mulLeft K y - t • LinearMap.id : G →ₗ[K] G).ker
  change ((L ⊓ P).map T ⊔ Q).map ρ ≤ D.ker ∧
    ((L ⊔ P).map ρ ⊓ H : Submodule K G) ≤
      (H ⊓ (Q ⊔ L.map T).map ρ).map D ⊓ D.ker
  let S := L ⊓ P
  let V := S.map T ⊔ Q
  let U := L ⊔ P
  have coupled : L ≤ V := rowFlag_plateau_le x T P Q L Y pq p q inc flat step
  have uv : U ≤ V := sup_le coupled (pq.trans le_sup_right)
  have scope : V ≤ Q ⊔ L.map T :=
    sup_le ((Submodule.map_mono (inf_le_left : S ≤ L)).trans le_sup_right) le_sup_left
  have kills (v : E) (hv : v ∈ V) : B v ∈ P := by
    obtain ⟨_,⟨s,hs,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨old,ho,a,ha,rfl⟩ := Submodule.mem_sup.mp (flat hs.1)
    have ap : a ∈ P := (P.add_mem_iff_right ho.1).mp hs.2
    rw [map_add,map_add,map_add,recover _ ha]
    exact P.add_mem (P.add_mem (tri _ ho.2) ap) (tri _ hz)
  have clockU (v : E) (hv : v ∈ U) : x*v ∈ U := by
    obtain ⟨l,hl,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨old,ho,a,ha,rfl⟩ := Submodule.mem_sup.mp (flat hl)
    have al : a ∈ L := (L.add_mem_iff_right (inc ho)).mp hl
    rw [mul_add,mul_add]
    exact Submodule.mem_sup.mpr
      ⟨x*a,(step _ al ha).1,x*old+x*z,P.add_mem (p _ ho.1) (p _ hz),by abel⟩
  have clockV (v : E) (hv : v ∈ V) : x*v ∈ V := by
    obtain ⟨_,⟨s,hs,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨old,ho,a,ha,rfl⟩ := Submodule.mem_sup.mp (flat hs.1)
    have al : a ∈ L := (L.add_mem_iff_right (inc ho)).mp hs.1
    have ap : a ∈ P := (P.add_mem_iff_right ho.1).mp hs.2
    have rel : x*T a=T (x*a)+a := (eq_sub_iff_add_eq.mp (step _ al ha).2).symm
    rw [map_add,mul_add,mul_add,rel]
    refine Submodule.mem_sup.mpr ⟨T (x*a),
      ⟨x*a,⟨(step _ al ha).1,p _ ap⟩,rfl⟩, x*T old+a+x*z,
      Q.add_mem (Q.add_mem (q _ ho.2) (pq ap)) (q _ hz),?_⟩
    abel
  have invU : MaskInvariant x U := clock_mask_invariant clockU
  have offV (v : E) (hv : x*v-t • v ∈ V) : v-blockMask x t v ∈ V := by
    have eq (i : Fin n) : (if x i=t then 0 else (x i-t)⁻¹)*(x*v-t • v) i =
        (v-blockMask x t v) i := by
      by_cases hit : x i = t
      · simp [hit,blockMask]
      · simp only [hit,ite_false,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
          blockMask,sub_zero]
        rw [←sub_mul,←mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hit),one_mul]
    have mem := clock_function_mem clockV (fun c => if c=t then 0 else (c-t)⁻¹) hv
    exact (funext eq) ▸ mem
  refine ⟨?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    rw [LinearMap.mem_ker,←factor _ (scope hv)]
    exact zero _ (kills _ hv)
  intro v hv
  obtain ⟨g,hg,rfl⟩ := hv.1
  have vg : ρ g ∈ H := hv.2
  have killed : ρ g ∈ D.ker := by
    rw [LinearMap.mem_ker,←factor g (scope (uv hg))]
    exact zero _ (kills _ (uv hg))
  refine ⟨?_,killed⟩
  let z := blockMask x t g
  have zm : z ∈ U := invU t g hg
  have zFixed : x*z=t • z := by
    funext i
    by_cases e : x i=t <;> simp [z,blockMask,e,Pi.smul_apply,smul_eq_mul]
  have restrictFixed : ρ z=ρ g := by
    have fixed : y*ρ g=t • ρ g := sub_eq_zero.mp (LinearMap.mem_ker.mp vg)
    funext j
    change ρ (blockMask x t g) j = ρ g j
    rw [mask]
    split_ifs with e
    · rfl
    · have eq := congrFun fixed j
      change y j*ρ g j=t*ρ g j at eq
      exact ((mul_eq_zero.mp (by rw [sub_mul,eq,sub_self] :
        (y j-t)*ρ g j=0)).resolve_left (sub_ne_zero.mpr e)).symm
  obtain ⟨l,hl,p',hp',hpEq⟩ := Submodule.mem_sup.mp zm
  obtain ⟨o,ho,a,ha,haEq⟩ := Submodule.mem_sup.mp (flat hl)
  have al : a ∈ L := (L.add_mem_iff_right (inc ho)).mp (haEq.symm ▸ hl)
  let b := o+p'
  have bp : b ∈ P := P.add_mem ho.1 hp'
  have dec : a+b=z := by rw [←hpEq,←haEq]; dsimp only [b]; abel
  have ad : x*a-t • a ∈ S := by
    have cancel : (x*a-t • a)+(x*b-t • b)=0 := by
      rw [←add_sub_add_comm,←mul_add,←smul_add,dec,zFixed,sub_self]
    refine ⟨L.sub_mem (step _ al ha).1 (L.smul_mem t al),?_⟩
    rw [eq_neg_of_add_eq_zero_left cancel]
    exact P.neg_mem (P.sub_mem (p _ bp) (P.smul_mem t bp))
  let μ := T a
  have comm : x*μ-t • μ = T (x*a-t • a)+a := by
    dsimp only [μ]
    rw [map_sub,map_smul,(step _ al ha).2]
    abel
  have away : μ-blockMask x t μ ∈ V := offV _ (by
    rw [comm]
    exact V.add_mem (Submodule.mem_sup_left ⟨_,ad,rfl⟩) (coupled al))
  have kept : blockMask x t μ ∈ Q ⊔ L.map T := by
    have both := (Q ⊔ L.map T).sub_mem (Submodule.mem_sup_right ⟨_,al,rfl⟩) (scope away)
    rwa [sub_sub_cancel] at both
  have maskH : ρ (blockMask x t μ) ∈ H := by
    apply LinearMap.mem_ker.mpr
    change y*ρ (blockMask x t μ)-t • ρ (blockMask x t μ)=0
    apply sub_eq_zero.mpr
    funext j
    simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mask]
    split_ifs with eq <;> simp [eq]
  refine ⟨ρ (blockMask x t μ),⟨maskH,⟨_,kept,rfl⟩⟩,?_⟩
  have killAway := zero _ (kills _ away)
  rw [map_sub,map_sub,sub_eq_zero] at killAway
  rw [←factor _ kept,←killAway]
  change ρ (B (T a))=ρ g
  rw [recover _ ha,←restrictFixed,←dec,map_add,zero _ bp,add_zero]

/-- The diagonal clock eigenspace is precisely a coordinate fiber. -/
private theorem clock_fiber_finrank {J : Type*} [Fintype J] (x : J → K) (t : K) :
    finrank K ((LinearMap.mulLeft K x - t • LinearMap.id : (J → K) →ₗ[K] (J → K)).ker) =
      Fintype.card {j : J // x j=t} := by
  classical
  let H := (LinearMap.mulLeft K x - t • LinearMap.id : (J → K) →ₗ[K] (J → K)).ker
  let ρ : H →ₗ[K] ({j : J // x j=t} → K) :=
    (LinearMap.funLeft K K Subtype.val).comp H.subtype
  have support (v : H) (i : J) (h : x i ≠ t) : (v : J → K) i=0 := by
    have eq : x*(v : J → K)-t • (v : J → K)=0 := LinearMap.mem_ker.mp v.property
    have cell := congrFun eq i
    change x i*v.val i-t*v.val i=0 at cell
    rw [←sub_mul] at cell
    exact (mul_eq_zero.mp cell).resolve_left (sub_ne_zero.mpr h)
  have inj : Function.Injective ρ := by
    intro u v eq
    apply Subtype.ext
    funext i
    by_cases hit : x i=t
    · exact congrFun eq ⟨i,hit⟩
    · rw [support u i hit,support v i hit]
  have onto : Function.Surjective ρ := by
    intro w
    let v (i : J) : K := if h : x i=t then w ⟨i,h⟩ else 0
    have mem : v ∈ H := by
      apply LinearMap.mem_ker.mpr
      funext i
      change x i*v i-t*v i=0
      by_cases eq : x i=t <;> simp [v,eq]
    exact ⟨⟨v,mem⟩,funext (fun i => by change v i.val=w i; simp [v,i.property])⟩
  change finrank K H = _
  exact (LinearEquiv.ofBijective ρ ⟨inj,onto⟩).finrank_eq.trans (finrank_fintype_fun_eq_card _)

/-- The same-clock preimages on a flat interval can be taken in
the restricted transported source (the earlier prefix plus the
transport of the full covered graph). This scope is kept even when
the primitive does not preserve the whole clock fiber. -/
theorem rowFlag_plateau_interval_fiber_scoped
    (x : E) (T : E →ₗ[K] E) (M : Matrix (Fin n) (Fin n) K) (lo hi e : ℕ) (inside : lo ≤ hi)
    (lower : ∀ i j, i.val < j.val+e → M i j=0)
    (Y : Submodule K E)
    (flat : rowPrefix K n (hi-e) ⊓ (rowPrefix K n hi).comap T ≤
      rowPrefix K n (lo-e) ⊓ (rowPrefix K n lo).comap T ⊔ Y)
    (clock : ∀ v∈Y, T (x*v)=x*T v-v)
    (recover : ∀ v∈Y, M.vecMulLinear (T v)=v)
    (t : K) :
    let J := {i : Fin n // lo ≤ i.val ∧ i.val < hi}
    let ρ : E →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let y : J → K := fun j => x j.val
    let D := (M.submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).vecMulLinear
    let H := (LinearMap.mulLeft K y-t • LinearMap.id : (J → K) →ₗ[K] (J → K)).ker
    let L := rowPrefix K n (hi-e) ⊓ (rowPrefix K n hi).comap T
    let U := ((L ⊔ rowPrefix K n (lo-e)).map ρ ⊓ H : Submodule K (J → K))
    let V := ((L ⊓ rowPrefix K n (lo-e)).map T ⊔ rowPrefix K n lo).map ρ
    V ≤ D.ker ∧ U ≤ (H ⊓ (rowPrefix K n lo ⊔ L.map T).map ρ).map D ⊓ D.ker ∧
      2*finrank K U ≤ Fintype.card {j : J // y j=t} := by
  classical
  let J := {i : Fin n // lo ≤ i.val ∧ i.val < hi}
  let ρ : E →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
  let y : J → K := fun j => x j.val
  let D := (M.submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).vecMulLinear
  let H := (LinearMap.mulLeft K y-t • LinearMap.id : (J → K) →ₗ[K] (J → K)).ker
  let L := rowPrefix K n (hi-e) ⊓ (rowPrefix K n hi).comap T
  let P := rowPrefix K n (lo-e)
  let Q := rowPrefix K n lo
  let U := ((L ⊔ P).map ρ ⊓ H : Submodule K (J → K))
  let V := ((L ⊓ P).map T ⊔ Q).map ρ
  change V ≤ D.ker ∧ U ≤ (H ⊓ (rowPrefix K n lo ⊔ L.map T).map ρ).map D ⊓ D.ker ∧
    2*finrank K U ≤ Fintype.card {j : J // y j=t}
  have stable (j : ℕ) (v : E) (hv : v ∈ rowPrefix K n j) : x*v ∈ rowPrefix K n j :=
    mem_rowPrefix.mpr fun i h => by rw [Pi.mul_apply,mem_rowPrefix.mp hv i h,mul_zero]
  have step (v) (hv : v∈L) (hy : v∈Y) : x*v∈L ∧ T (x*v)=x*T v-v := by
    refine ⟨⟨stable _ _ hv.1,?_⟩,clock v hy⟩
    change T (x*v) ∈ rowPrefix K n hi
    rw [clock v hy]
    exact (rowPrefix K n hi).sub_mem (stable _ _ hv.2) (rowPrefix_mono (Nat.sub_le _ _) hv.1)
  have triangle (v : E) (hv : v∈Q) : M.vecMulLinear v ∈ P := by
    apply mem_rowPrefix.mpr
    intro j hj
    change (∑ i, v i*M i j)=0
    apply Finset.sum_eq_zero
    intro i _
    by_cases inQ : i.val < lo
    · rw [lower _ _ (by omega),mul_zero]
    · rw [mem_rowPrefix.mp hv i inQ,zero_mul]
  have zero (v : E) (hv : v∈P) : ρ v=0 := by
    funext i
    exact mem_rowPrefix.mp hv i.val (by have := i.property.1; omega)
  have locality (v : E) (hv : v∈Q ⊔ L.map T) : ρ (M.vecMulLinear v)=D (ρ v) := by
    have within : Q ⊔ L.map T ≤ rowPrefix K n hi :=
      sup_le (rowPrefix_mono inside) (Submodule.map_le_iff_le_comap.mpr inf_le_right)
    funext j
    change (∑ i, v i*M i j.val) = ∑ i : J, v i.val*M i.val j.val
    have off : (∑ i : {i : Fin n // ¬ (lo ≤ i.val ∧ i.val < hi)}, v i.val*M i.val j.val)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases left : i.val.val < lo
      · rw [lower _ _ (by have := j.property.1; omega),mul_zero]
      · have right : ¬ i.val.val < hi := fun z => i.property ⟨le_of_not_gt left,z⟩
        rw [mem_rowPrefix.mp (within hv) i.val right,zero_mul]
    have eq := Fintype.sum_subtype_add_sum_subtype (fun (i : Fin n) => lo ≤ i.val ∧ i.val < hi)
      (fun i => v i*M i j.val)
    rw [off,add_zero] at eq
    exact eq.symm
  have geometry : V ≤ D.ker ∧ U ≤ (H ⊓ (rowPrefix K n lo ⊔ L.map T).map ρ).map D ⊓ D.ker :=
    rowFlag_plateau_restrict_fiber x y T M.vecMulLinear D ρ P Q L Y
      (rowPrefix_mono (Nat.sub_le _ _)) (stable (lo-e)) (stable lo)
      (inf_le_inf (rowPrefix_mono (Nat.sub_le_sub_right inside e))
        (Submodule.comap_mono (rowPrefix_mono inside))) flat step recover triangle zero locality
      (fun _ _ _ => rfl) t
  refine ⟨geometry.1,geometry.2,?_⟩
  have bound := two_finrank_le_of_kernel_and_fiber_image D U H inf_le_right
    (geometry.2.trans inf_le_right)
    ((geometry.2.trans inf_le_left).trans (Submodule.map_mono inf_le_left))
  exact bound.trans_eq (clock_fiber_finrank y t)

/-- On a flat prefix interval a triangular primitive restricts
canonically to its physical block. The transported earlier rows are
killed by that block. In each clock fiber the new rows lie in both
the kernel and the same-fiber image, so their rank is at most half
the clock's physical multiplicity in the interval. -/
theorem rowFlag_plateau_interval_fiber
    (x : E) (T : E →ₗ[K] E) (M : Matrix (Fin n) (Fin n) K) (lo hi e : ℕ) (inside : lo ≤ hi)
    (lower : ∀ i j, i.val < j.val+e → M i j=0)
    (Y : Submodule K E)
    (flat : rowPrefix K n (hi-e) ⊓ (rowPrefix K n hi).comap T ≤
      rowPrefix K n (lo-e) ⊓ (rowPrefix K n lo).comap T ⊔ Y)
    (clock : ∀ v∈Y, T (x*v)=x*T v-v)
    (recover : ∀ v∈Y, M.vecMulLinear (T v)=v)
    (t : K) :
    let J := {i : Fin n // lo ≤ i.val ∧ i.val < hi}
    let ρ : E →ₗ[K] (J → K) := LinearMap.funLeft K K Subtype.val
    let y : J → K := fun j => x j.val
    let D := (M.submatrix (Subtype.val : J → Fin n) (Subtype.val : J → Fin n)).vecMulLinear
    let H := (LinearMap.mulLeft K y-t • LinearMap.id : (J → K) →ₗ[K] (J → K)).ker
    let L := rowPrefix K n (hi-e) ⊓ (rowPrefix K n hi).comap T
    let U := ((L ⊔ rowPrefix K n (lo-e)).map ρ ⊓ H : Submodule K (J → K))
    let V := ((L ⊓ rowPrefix K n (lo-e)).map T ⊔ rowPrefix K n lo).map ρ
    V ≤ D.ker ∧ U ≤ H.map D ⊓ D.ker ∧
      2*finrank K U ≤ Fintype.card {j : J // y j=t} := by
  obtain ⟨zero, reach, size⟩ :=
    rowFlag_plateau_interval_fiber_scoped x T M lo hi e inside lower Y flat clock recover t
  exact ⟨zero, reach.trans (inf_le_inf_right _ (Submodule.map_mono inf_le_left)), size⟩

end RKResearch.Certified.Graded.Chronological
