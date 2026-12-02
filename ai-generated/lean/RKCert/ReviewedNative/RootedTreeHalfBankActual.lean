module

public import RKCert.ReviewedNative.RootedTreeHalfBank
import Mathlib.Tactic.Ring

@[expose] public section

/-! A checked half-bank of normalized stage vectors and dual rows attains
the reviewed RK order predicate when its two physical readouts intertwine
the actual chronological matrix, elementary product, and affine coordinate. -/
namespace RKResearch.Certified.RootedTreeHalfBank

open FiniteRootedTree
open scoped Matrix

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]

structure Physical (A : Matrix ι ι R) (v0 : V) (f : Nat → Join R V) where
  stage : V →ₗ[R] (ι → R)
  mass : V →ₗ[R] R
  stage_leaf : stage v0=1
  mass_leaf : mass v0=1
  stage_join : ∀ n a c, stage (f n a c)=stage a * ((n:R) • (A *ᵥ stage c))
  mass_join : ∀ n a c, mass (f n a c)=mass a * mass c

variable {A : Matrix ι ι R} {v0 : V} {f : Nat → Join R V}

theorem Physical.correct (D : Physical A v0 f) (t : FiniteRootedTree) :
    D.stage (feature v0 f t) = (t.forestFactorial:R) • Φ t A ∧
    D.mass (feature v0 f t) = 1 := by
  induction t with
  | leaf =>
    refine ⟨?_,D.mass_leaf⟩
    simpa only [feature,forestFactorial,PNat.val_ofNat,Nat.cast_one,one_smul,Φ] using D.stage_leaf
  | butcherProduct a c ha hc =>
    constructor
    · rw [feature,D.stage_join,ha.1,hc.1,Matrix.mulVec_smul]
      ext i
      simp only [Φ,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,forestFactorial,PNat.mul_coe,Nat.cast_mul]
      ring
    · rw [feature,D.mass_join,ha.2,hc.2,one_mul]

def Physical.residual (D : Physical A v0 f) (b : ι → R) (n : Nat) : Row R V where
  toFun v := (n:R) * (b ⬝ᵥ D.stage v) - D.mass v
  map_add' x y := by
    simp only [map_add,dotProduct_add,mul_add]
    ring
  map_smul' s x := by
    simp only [map_smul,dotProduct_smul,smul_eq_mul,RingHom.id_apply]
    ring

theorem Physical.hasOrder {p k : Nat} (D : Physical A v0 f)
    (B : Bank R V p k v0 f) (b : ι → R)
    (hlow : ∀ n, 0<n → n≤p → n≤k → ∀ x∈B.low n, D.residual b n x=0)
    (hhigh : ∀ n, k<n → n≤p → D.residual b n∈Submodule.span R (B.high n)) :
    HasOrder p A b := by
  intro t ht
  have h := B.output (D.residual b) hlow hhigh t ht
  change (t.order:R) * (b ⬝ᵥ D.stage (feature v0 f t))-D.mass (feature v0 f t)=0 at h
  obtain ⟨stage,mass⟩ := D.correct t
  rw [stage,mass,dotProduct_smul,smul_eq_mul] at h
  simpa only [factorial,PNat.mul_coe,Nat.cast_mul,mul_assoc] using sub_eq_zero.mp h

end RKResearch.Certified.RootedTreeHalfBank
