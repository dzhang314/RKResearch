module

public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

public section

/-! # Block elimination for both complementary kernels

For the square, the first block elimination inserts the inverse
of the weight I + E D⁻² F between the two Schur factors. The plain
square of the Schur complement need not give the same kernel.
-/

namespace RKResearch.Certified.Graded

/-- The retained-coordinate projection identifies both kernels.
The implicit block is D, the retained block is B, and the square
weight is W = I + E D⁻² F. No commutation of the Schur factor
with its weight is assumed. -/
theorem block_schur_kernel_projection_equivs
    {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (T : (U × V) →ₗ[R] (U × V)) (D : U ≃ₗ[R] U)
    (F : V →ₗ[R] U) (E : U →ₗ[R] V) (B : V →ₗ[R] V)
    (blocks : ∀ u v, T (u,v)=(D u+F v,E u+B v))
    (W : V ≃ₗ[R] V) (weight : ∀ v, W v=v+E (D.symm (D.symm (F v)))) :
    let L := B-E.comp (D.symm.toLinearMap.comp F)
    let M := L.comp (W.symm.toLinearMap.comp L)
    (∃ e : T.ker ≃ₗ[R] L.ker, ∀ x : T.ker, (e x).val=x.val.2) ∧
      (∃ e : (T.comp T).ker ≃ₗ[R] M.ker, ∀ x : (T.comp T).ker, (e x).val=x.val.2) := by
  classical
  intro L M
  have coords (x : U × V) : T x=(D x.1+F x.2,E x.1+B x.2) := by
    rcases x with ⟨u,v⟩
    exact blocks u v
  have implicit (u : U) (v : V) (a : U) (eq : D u+F v=a) :
      u=D.symm a-D.symm (F v) := by
    apply D.injective
    rw [map_sub,D.apply_symm_apply,D.apply_symm_apply]
    exact eq_sub_of_add_eq eq
  have killed (x : U × V) :
      T x=0 ↔ x.1=-D.symm (F x.2) ∧ L x.2=0 := by
    constructor
    · intro zero
      have e := coords x
      rw [zero] at e
      have fst : D x.1+F x.2=0 := (congrArg Prod.fst e).symm
      have head := implicit x.1 x.2 0 fst
      rw [map_zero,zero_sub] at head
      have snd : E x.1+B x.2=0 := (congrArg Prod.snd e).symm
      rw [head,map_neg] at snd
      refine ⟨head,?_⟩
      change B x.2-E (D.symm (F x.2))=0
      rwa [sub_eq_add_neg,add_comm]
    · rintro ⟨head,tail⟩
      rw [coords,head,map_neg,map_neg,D.apply_symm_apply]
      apply Prod.ext
      · exact neg_add_cancel (F x.2)
      · change -E (D.symm (F x.2))+B x.2=0
        change B x.2-E (D.symm (F x.2))=0 at tail
        rwa [sub_eq_add_neg,add_comm] at tail
  let p₁ := ((LinearMap.snd R U V).comp T.ker.subtype).codRestrict L.ker
    (fun x => LinearMap.mem_ker.mpr ((killed x.val).mp (LinearMap.mem_ker.mp x.property)).2)
  have bij₁ : Function.Bijective p₁ := by
    constructor
    · intro x y eq
      have v : x.val.2=y.val.2 := congrArg Subtype.val eq
      have x' := ((killed x.val).mp (LinearMap.mem_ker.mp x.property)).1
      have y' := ((killed y.val).mp (LinearMap.mem_ker.mp y.property)).1
      exact Subtype.ext (Prod.ext (by rw [x',y',v]) v)
    · intro v
      let x : U × V := (-D.symm (F v.val),v.val)
      have hx : x∈T.ker := LinearMap.mem_ker.mpr ((killed x).mpr
        ⟨rfl,LinearMap.mem_ker.mp v.property⟩)
      exact ⟨⟨x,hx⟩,Subtype.ext rfl⟩
  have twice (x : U × V) (zero : T (T x)=0) :
      x.1=-D.symm (D.symm (F (T x).2))-D.symm (F x.2) ∧
      (T x).2=W.symm (L x.2) ∧ L (T x).2=0 := by
    let y := T x
    obtain ⟨first,tail⟩ := (killed y).mp zero
    have fx : D x.1+F x.2=y.1 := (congrArg Prod.fst (coords x)).symm
    have head := implicit x.1 x.2 y.1 fx
    rw [first,map_neg] at head
    have sy : y.2=E x.1+B x.2 := congrArg Prod.snd (coords x)
    have balance : W y.2=L x.2 := by
      rw [weight]
      change y.2+E (D.symm (D.symm (F y.2)))=B x.2-E (D.symm (F x.2))
      nth_rw 1 [sy]
      rw [head,map_sub,map_neg]
      abel
    exact ⟨head,((congrArg W.symm balance).symm.trans (W.symm_apply_apply _)).symm,tail⟩
  let p₂ := ((LinearMap.snd R U V).comp (T.comp T).ker.subtype).codRestrict M.ker (fun x => by
    obtain ⟨_,read,dead⟩ := twice x.val (LinearMap.mem_ker.mp x.property)
    apply LinearMap.mem_ker.mpr
    change L (W.symm (L x.val.2))=0
    rwa [← read])
  have bij₂ : Function.Bijective p₂ := by
    constructor
    · intro x y eq
      have v : x.val.2=y.val.2 := congrArg Subtype.val eq
      obtain ⟨left,read,_⟩ := twice x.val (LinearMap.mem_ker.mp x.property)
      obtain ⟨right,read',_⟩ := twice y.val (LinearMap.mem_ker.mp y.property)
      exact Subtype.ext (Prod.ext (by rw [left,right,read,read',v]) v)
    · intro v
      let w := W.symm (L v.val)
      let u := -D.symm (D.symm (F w))-D.symm (F v.val)
      have zw : L w=0 := LinearMap.mem_ker.mp v.property
      have balance : w+E (D.symm (D.symm (F w)))=L v.val :=
        (weight w).symm.trans (W.apply_symm_apply _)
      have prod : T (u,v.val)=(-D.symm (F w),w) := by
        rw [blocks]
        apply Prod.ext
        · change D u+F v.val=-D.symm (F w)
          dsimp only [u]
          rw [map_sub,map_neg,D.apply_symm_apply,D.apply_symm_apply,sub_add_cancel]
        · change E u+B v.val=w
          dsimp only [u]
          rw [map_sub,map_neg]
          change w+E (D.symm (D.symm (F w)))=B v.val-E (D.symm (F v.val)) at balance
          calc
            _ = B v.val-E (D.symm (F v.val))-E (D.symm (D.symm (F w))) := by abel
            _ = w := (eq_sub_of_add_eq balance).symm
      have hx : (u,v.val)∈(T.comp T).ker := by
        apply LinearMap.mem_ker.mpr
        change T (T (u,v.val))=0
        rw [prod]
        exact (killed _).mpr ⟨rfl,zw⟩
      exact ⟨⟨(u,v.val),hx⟩,Subtype.ext rfl⟩
  exact ⟨⟨LinearEquiv.ofBijective p₁ bij₁,fun _ => rfl⟩,
    ⟨LinearEquiv.ofBijective p₂ bij₂,fun _ => rfl⟩⟩

end RKResearch.Certified.Graded
