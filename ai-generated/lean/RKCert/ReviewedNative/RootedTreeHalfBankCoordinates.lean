module

public import RKCert.ReviewedNative.RootedTreeHalfBankActual
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Prod

@[expose] public section

/-! Change coordinates of a two-sided state, preserving the actual stage
read and affine scalar. In particular split stages plus an affine scalar
are numbered by a single finite index with the affine entry last. -/
namespace RKResearch.Certified.RootedTreeHalfBank

open scoped BigOperators Matrix

variable {R V W ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def changeJoin (e : V≃ₗ[R]W) (f : Join R V) : Join R W :=
  ((f.compr₂ e.toLinearMap).compl₂ e.symm.toLinearMap).comp e.symm.toLinearMap

theorem changeJoin_apply (e : V≃ₗ[R]W) (f : Join R V) (a b : W) :
    changeJoin e f a b=e (f (e.symm a) (e.symm b)) := rfl

def Physical.coordinates [Fintype ι] {A : Matrix ι ι R} {v : V} {f : Nat→Join R V}
    (M : Physical A v f) (e : V≃ₗ[R]W) :
    Physical A (e v) (fun n => changeJoin e (f n)) where
  stage := M.stage.comp e.symm.toLinearMap
  mass := M.mass.comp e.symm.toLinearMap
  stage_leaf := by simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using M.stage_leaf
  mass_leaf := by simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] using M.mass_leaf
  stage_join n a c := by
    change M.stage (e.symm (e (f n (e.symm a) (e.symm c))))=_
    rw [e.symm_apply_apply]
    exact M.stage_join n _ _
  mass_join n a c := by
    change M.mass (e.symm (e (f n (e.symm a) (e.symm c))))=_
    rw [e.symm_apply_apply]
    exact M.mass_join n _ _

section packed
variable {m : Nat}

def pack (e : Fin m ≃ ι) (u : (ι→R)×R) : Fin (m+1)→R :=
  Fin.lastCases u.2 (fun j => u.1 (e j))

def unpack (e : Fin m ≃ ι) (v : Fin (m+1)→R) : (ι→R)×R :=
  (fun j => v ((e.symm j).castSucc),v (Fin.last m))

omit [CommRing R] in
theorem pack_front (e : Fin m ≃ ι) (u : (ι→R)×R) (j : Fin m) :
    pack e u j.castSucc=u.1 (e j) := Fin.lastCases_castSucc _

omit [CommRing R] in
theorem pack_last (e : Fin m ≃ ι) (u : (ι→R)×R) :
    pack e u (Fin.last m)=u.2 := Fin.lastCases_last

def packedEquiv (e : Fin m ≃ ι) : ((ι→R)×R)≃ₗ[R](Fin (m+1)→R) where
  toFun := pack e
  invFun := unpack e
  left_inv u := by
    apply Prod.ext
    · funext i
      simp only [unpack,pack_front,e.apply_symm_apply]
    · exact pack_last e u
  right_inv v := by
    funext i
    induction i using Fin.lastCases with
    | last => exact pack_last e _
    | cast j => simp only [pack_front,unpack,e.symm_apply_apply]
  map_add' u v := by
    funext i
    induction i using Fin.lastCases with
    | last => simp only [pack_last,Pi.add_apply]; rfl
    | cast j => simp only [pack_front,Pi.add_apply]; rfl
  map_smul' r u := by
    funext i
    induction i using Fin.lastCases with
    | last => simp only [pack_last,Pi.smul_apply]; rfl
    | cast j => simp only [pack_front,Pi.smul_apply]; rfl

theorem pack_dot [Fintype ι] (e : Fin m ≃ ι) (u v : (ι→R)×R) :
    pack e u ⬝ᵥ pack e v=u.1 ⬝ᵥ v.1+u.2*v.2 := by
  change (∑ i, pack e u i*pack e v i)=_
  rw [Fin.sum_univ_castSucc]
  simp only [pack_front,pack_last]
  exact congrArg (fun x => x+u.2*v.2) (Equiv.sum_comp e (fun j => u.1 j*v.1 j))

end packed
end RKResearch.Certified.RootedTreeHalfBank
