module

public import RKCert.ReviewedNative.GradedPrefix
public import RKCert.ReviewedNative.GradedProducts
public import RKCert.ReviewedNative.GradedPrimitives
public import RKCert.ReviewedNative.Explicit
public import RKCert.ReviewedNative.ERK4TerminalClock
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section
namespace RKResearch.Certified.ERK10SixEarlyScope
open RKResearch Polynomial
open RKResearch.Certified.Graded
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 520000

variable {K : Type*} [Field K]

abbrev early (i : Fin 6) : Fin 15 := Fin.castLE (by decide) i

/-- On six distinct early clocks, the literal normalized defects through
tree size five can be isolated by actual marked order ten. All high
normalizations are only used through the stated zero-space purity gate. -/
theorem early_scored_defect_zero
    {A : Matrix (Fin 15) (Fin 15) K} {w : Fin 15→K}
    (ho : HasOrder 10 A w)
    (hinj : Function.Injective (fun j : Fin 6=>nodes A (early j)))
    (high : ∀ v ∈ zeroSpace A 4, ∀ j : Fin 15, 6 ≤ j.val → v j=0)
    (i : Fin 6) (u : Fin 15→K) (hu : u ∈ zeroSpace A 4) :
    w (early i)*u (early i)=0 := by
  classical
  let loc : Fin 6→K := fun j=>nodes A (early j)
  let z := loc i
  let S : Finset K := Finset.univ.image loc
  let L : Polynomial K := Lagrange.basis S id z
  have zS : z ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hS : S.card=6 := by
    unfold S
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  have idInj : Set.InjOn (id : K→K) (↑S : Set K) := Set.injOn_id _
  have degree : L.natDegree ≤ 5 := by
    dsimp only [L]
    rw [Lagrange.natDegree_basis idInj zS,hS]
  have hL := evalNodes_mem_treeSpace A L degree
  have hP : u*evalNodes A L ∈ zeroSpace A (4+5) :=
    zeroSpace_mul_treeSpace ho (by decide : 5+1≤10) hu hL
  have hOut : probe A w 0 (u*evalNodes A L)=0 :=
    LinearMap.mem_ker.mp ((probe_zeroSpace (j:=4+5) (k:=0) ho (by decide)) hP)
  change (∑ j : Fin 15, (w j*(nodes A j)^0)*
    (u j*L.eval (nodes A j)))=0 at hOut
  simp only [pow_zero,mul_one] at hOut
  have hLz : L.eval z=1 := Lagrange.eval_basis_self idInj zS
  have e (j : Fin 15) (hj : j ≠ early i) :
      w j*(u j*L.eval (nodes A j))=0 := by
    by_cases hj6 : j.val<6
    · let k : Fin 6 := ⟨j.val,hj6⟩
      have E : early k=j := Fin.ext rfl
      have locJ : loc k=nodes A j := congrArg (nodes A) E
      have jz : nodes A j≠z := by
        intro jz
        have eq : loc k=loc i := locJ.trans jz
        exact hj (E.symm.trans (congrArg early (hinj eq)))
      have jS : nodes A j ∈ S :=
        Finset.mem_image.mpr ⟨k,Finset.mem_univ _,locJ⟩
      have hZ : L.eval (nodes A j)=0 :=
        Lagrange.eval_basis_of_ne (s:=S) (v:=id) (fun h=>jz h.symm) jS
      rw [hZ,mul_zero,mul_zero]
    · rw [high u hu j (by omega),zero_mul,mul_zero]
  rw [Finset.sum_eq_single (early i) (fun j _ hj=>e j hj)
    (fun h=>False.elim (h (Finset.mem_univ _)))] at hOut
  change w (early i)*(u (early i)*L.eval z)=0 at hOut
  rw [hLz,mul_one] at hOut
  exact hOut

/-- Physical widening of the Stepanov-type exclusion: with arbitrary
early coefficients and arbitrarily signed weights, only origin and old
row six can carry weight under the actual high purity and six-clock
distinctness hypotheses. No quadrature node location is assumed. -/
theorem old_2_to_5_unscored
    {A : Matrix (Fin 15) (Fin 15) K} {w : Fin 15→K}
    (ha : ERK A) (ho : HasOrder 10 A w)
    (hinj : Function.Injective (fun j : Fin 6=>nodes A (early j)))
    (high : ∀ v ∈ zeroSpace A 4, ∀ j : Fin 15, 6 ≤ j.val → v j=0)
    (i : Fin 6) (hlo : 1 ≤ i.val) (hhi : i.val ≤ 4) : w (early i)=0 := by
  by_contra hi
  let j := early i
  have strict (i k : Fin 15) (hik : i≤k) : A i k=0 := ha hik
  have origin : nodes A 0=0 := by
    change (A *ᵥ (1:Fin 15→K)) 0=0
    rw [Matrix.mulVec_apply_eq_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [strict 0 k (Fin.zero_le _),zero_mul]
  have nz : nodes A j≠0 := by
    intro hz
    have e : nodes A (early i)=nodes A (early 0) := hz.trans origin.symm
    have v : i=(0:Fin 6) := hinj e
    simp [v] at hlo
  have clean : ∀ u ∈ zeroSpace A 4, u j=0 := by
    intro u hu
    exact (mul_eq_zero.mp (early_scored_defect_zero ho hinj high i u hu)).resolve_left hi
  have hP := exact_receiver_prefix_order strict j 4 nz clean
  have hS : ∀ p q : Fin j.val, p≤q →
      ((nodes A j)⁻¹ • prefixMatrix A j.isLt.le) p q=0 := by
    intro p q h
    change (nodes A j)⁻¹*A (Fin.castLE j.isLt.le p) (Fin.castLE j.isLt.le q)=0
    rw [strict _ _ h,mul_zero]
  have hMin := explicit_order_le_stages hS hP
  have j4 : j=(4:Fin 15) := Fin.ext (by change i.val=4; change 4 ≤ i.val at hMin; omega)
  have nz4 : nodes A 4≠0 := j4 ▸ nz
  have clean4 : ∀ u ∈ zeroSpace A 4, u (4:Fin 15)=0 := j4 ▸ clean
  let hk : 4≤15 := by decide
  let P := prefixMatrix A hk
  let r := (nodes A (4:Fin 15))⁻¹
  have hO4 : HasOrder 4 (r•P) (fun k : Fin 4=>r*A 4 (Fin.castLE hk k)) :=
    exact_receiver_prefix_order strict (4:Fin 15) 4 nz4 clean4
  have hE4 : ERK (r•P) := by
    intro p q h
    change r*A (Fin.castLE hk p) (Fin.castLE hk q)=0
    rw [strict _ _ h,mul_zero]
  have T := ERK4TerminalClock.terminal_one hE4 hO4
  have term : nodes P 3=nodes A 3 := by
    exact congrFun (prefix_mulVec strict hk (1:Fin 15→K)) (3:Fin 4)
  change ((r•P)*ᵥ (1:Fin 4→K)) 3=1 at T
  rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul] at T
  change r*nodes P 3=1 at T
  rw [term] at T
  have equal : nodes A 3=nodes A 4 := by
    calc
      _ = nodes A 4*(r*nodes A 3) := by simp [r,←mul_assoc,nz4]
      _ = _ := by rw [T,mul_one]
  have h : (3:Fin 6)=4 := hinj equal
  exact (by decide : (3:Fin 6)≠4) h

end
end RKResearch.Certified.ERK10SixEarlyScope

#print axioms RKResearch.Certified.ERK10SixEarlyScope.early_scored_defect_zero
#print axioms RKResearch.Certified.ERK10SixEarlyScope.old_2_to_5_unscored
