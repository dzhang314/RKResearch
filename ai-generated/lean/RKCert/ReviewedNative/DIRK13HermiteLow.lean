module

public import RKCert.ReviewedNative.DIRK13HermitePhysical
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal forward low stage profiles are derived from the old
six-size Hermite decoder and the exact physical restoration. No low
weighted order or higher rooted order is assumed. -/
namespace RKResearch.Certified.Graded.DIRK13Hermite

open RKResearch FiniteRootedTree Polynomial
open scoped Polynomial Matrix FiniteRootedTree
open DualMoment11.Jacobi (primitive)

variable {α β : Type*} [Fintype α] [Fintype β]
variable {A : Matrix (Sum α β) (Sum α β) ℝ} {Aold : Matrix α α ℝ}
  {N : Matrix β β ℝ} {dec : (α→ℝ) →ₗ[ℝ] ℝ[X]} {b : Sum α β→ℝ}
  {G H : β→ℝ} {a e d : α}

structure LowDecoder (A : Matrix (Sum α β) (Sum α β) ℝ)
    (Aold : Matrix α α ℝ) (N : Matrix β β ℝ) (dec : (α→ℝ) →ₗ[ℝ] ℝ[X])
    (a e d : α) where
  sigma : ℝ[X]
  restore : mat N (ev (cnew A) sigma)=ev (cnew A) (primitive sigma)
  restoreCopy : ∀ i, copies a e d i → (primitive sigma).eval (cold A i)=0
  trace : ∀ t : FiniteRootedTree, (t.order : ℕ)≤6 → ∃ μ : ℝ,
    dec (normTree Aold t)=X^((t.order:ℕ)-1)+μ • sigma

namespace Physical
variable (F : Physical A Aold N dec b G H a e d)
include F

theorem oldNorm (t : FiniteRootedTree) : old (normTree A t)=normTree Aold t := by
  induction t with
  | leaf =>
    ext i
    simp only [normTree_leaf,old_apply,Pi.one_apply]
  | butcherProduct t u ht hu =>
    rw [SufficientFlags.normalized_join A t u,SufficientFlags.normalized_join Aold t u]
    ext i
    have h1 := congrFun ht i
    have h2 := congrFun (F.oldAction (normTree A u)) i
    simp only [old_apply] at h1 h2
    simp only [old_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h1,h2,hu]

private theorem livePrimitive (L : LowDecoder A Aold N dec a e d)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤6)
    (hl : ∀ i, live a e d i → normTree A t i=(nodes A i)^((t.order:ℕ)-1)) :
    ∀ i, live a e d i → ((t.order:ℕ):ℝ)*mat A (normTree A t) i=(nodes A i)^(t.order:ℕ) := by
  let k := (t.order:ℕ)-1
  have m : k+1=(t.order:ℕ) := by have := t.order.pos; omega
  obtain ⟨μ,basis⟩ := L.trace t ht
  have decode : dec (old (normTree A t))=X^k+μ • L.sigma := by
    rw [F.oldNorm]
    exact basis
  have n0 : new (normTree A t)=ev (cnew A) (X^k) := by
    rw [ev_pow]
    ext i
    simp only [new_apply,Pi.pow_apply]
    exact hl (.inr i) trivial
  have e0 : excess A dec (normTree A t)=-(μ • ev (cnew A) L.sigma) := by
    rw [excess_apply,n0,decode,map_add,map_smul]
    abel
  have nn : new (mat A (normTree A t))=ev (cnew A) (primitive (X^k)) := by
    rw [F.newAction,decode,e0]
    simp only [map_add,map_neg,map_smul,L.restore]
    abel
  have endpoint : ∀ i, live a e d i → mat A (normTree A t) i =
      (primitive (X^k)).eval (nodes A i) := by
    intro i hi
    cases i with
    | inr i =>
      have h := congrFun nn i
      simpa only [new_apply,ev_fun] using h
    | inl i =>
      have h1 := congrFun (F.oldAction (normTree A t)) i
      simp only [old_apply] at h1
      rw [h1,←F.copyJ (old (normTree A t)) i hi,decode]
      simp only [map_add,map_smul,eval_add,eval_smul,L.restoreCopy i hi,smul_zero,add_zero]
      rfl
  intro i hi
  rw [endpoint i hi,Jpow,eval_smul,eval_pow,eval_X,smul_eq_mul,m,←mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr t.order.ne_zero),one_mul]

/-- True old-copy and new-row pure profiles through physical size seven. -/
theorem liveNorm (L : LowDecoder A Aold N dec a e d) (t : FiniteRootedTree)
    (ht : (t.order:ℕ)≤7) (i : Sum α β) (hi : live a e d i) :
    normTree A t i=(nodes A i)^((t.order:ℕ)-1) := by
  induction t generalizing i with
  | leaf => simp [order]
  | butcherProduct t u iht ihu =>
    have htu : ((t ◂ u).order:ℕ)=(t.order:ℕ)+(u.order:ℕ) := by simp only [order,PNat.add_coe]
    have p1 := t.order.pos
    have p2 := u.order.pos
    have u6 : (u.order:ℕ)≤6 := by omega
    have hcut : ∀ j, live a e d j → normTree A u j=(nodes A j)^((u.order:ℕ)-1) := by
      intro j hj
      exact ihu (by omega) j hj
    have a1 := F.livePrimitive L u u6 hcut i hi
    simp only [SufficientFlags.normalized_join,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,a1,htu]
    rw [iht (by omega) i hi,←pow_add]
    congr 1
    omega

/-- All genuine normalized low differences vanish on the exact live
support before taking any weighted sum. -/
theorem lowVisible (L : LowDecoder A Aold N dec a e d) {v : Sum α β→ℝ}
    (hv : v∈zeroSpace A 6) (i : Sum α β) (hi : live a e d i) : v i=0 := by
  have p : zeroSpace A 6 ≤ (LinearMap.proj i).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,u,he,ht,rfl⟩
    change (normTree A t-normTree A u) i=0
    have hu : (u.order:ℕ)≤7 := by simpa only [←he] using ht
    simp only [Pi.sub_apply,F.liveNorm L t ht i hi,F.liveNorm L u hu i hi,he,sub_self]
  exact p hv

/-- The native full order theorem from the old low decoder and the exact
physical fold, with no premise about higher rooted weights. -/
theorem realFoldOrder (L : LowDecoder A Aold N dec a e d) : HasOrder 13 A b :=
  (F.toFold (fun _ hv _ hi => F.lowVisible L hv _ hi)).hasOrder

theorem realFoldExact (L : LowDecoder A Aold N dec a e d)
    (bad : (14:ℝ)*row b ((nodes A)^13)≠1) : HasOrder 13 A b ∧ ¬ HasOrder 14 A b :=
  (F.toFold (fun _ hv _ hi => F.lowVisible L hv _ hi)).exactOrder bad

end Physical
end RKResearch.Certified.Graded.DIRK13Hermite

#print axioms RKResearch.Certified.Graded.DIRK13Hermite.Physical.realFoldOrder
#print axioms RKResearch.Certified.Graded.DIRK13Hermite.Physical.realFoldExact
