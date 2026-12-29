module
public import RKCert.ReviewedNative.DiagonalTreeShiftMatrix

@[expose] public section
namespace RKResearch.Certified.FilteredShift
open RKResearch FiniteRootedTree DiagonalTreeShift
open scoped FiniteRootedTree Matrix Classical
noncomputable section

variable (R : Type*) [CommSemiring R]

def low (n : ℕ) : Submodule R (TreeCombination R) :=
  Submodule.span R { x | ∃ t : FiniteRootedTree,t.order.val≤n+1 ∧ x=atom R t }

theorem atom_mem {n : ℕ} (t : FiniteRootedTree) (h : t.order.val≤n+1) :
    atom R t∈low R n := Submodule.subset_span ⟨t,h,rfl⟩

theorem low_mono {n m : ℕ} (h : n≤m) : low R n≤low R m := by
  apply Submodule.span_mono
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t,by omega,rfl⟩

theorem unary_mem {n : ℕ} {x : TreeCombination R} (hx : x∈low R n) :
    unary R x∈low R (n+1) := by
  change x∈Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,rfl⟩:=hx
    rw [unary_atom]
    apply atom_mem
    simp only [order,PNat.add_coe,PNat.one_coe]
    omega
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem join_mem {n m : ℕ} {x y : TreeCombination R}
    (hx : x∈low R n) (hy : y∈low R m) :
    join R x y∈low R (n+m) := by
  apply Submodule.span_induction₂ (p:=fun x y _ _=>join R x y∈low R (n+m))
    _ _ _ _ _ _ _ hx hy
  · rintro _ _ ⟨t,ht,rfl⟩ ⟨u,hu,rfl⟩
    rw [join_atom]
    apply atom_mem
    rw [order_rootedSum,PNat.sub_coe]
    have ht0:=t.order.pos
    have hu0:=u.order.pos
    have h : (1 : ℕ+) < t.order+u.order := by
      change 1 < (t.order+u.order).val
      rw [PNat.add_coe]; omega
    simp only [if_pos h,PNat.add_coe,PNat.one_coe]
    omega
  · intro y _; simp
  · intro x _; simp
  · intro x y z _ _ _ hx hy
    rw [map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  · intro x y z _ _ _ hx hy
    rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x y _ _ hx
    rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ a hx
  · intro a x y _ _ hx
    rw [map_smul]; exact Submodule.smul_mem _ a hx

theorem expand_mem (a : R) (t : FiniteRootedTree) :
    expand R a t∈low R (t.order.val-1) := by
  induction t with
  | leaf => simp only [expand]; apply atom_mem; decide
  | butcherProduct t u ht hu =>
    rw [expand]
    have h1 := unary_mem R hu
    have h2 : a • expand R a u∈low R (u.order.val-1+1) :=
      low_mono R (Nat.le_succ _) (Submodule.smul_mem _ a hu)
    have h3 := join_mem R ht (Submodule.add_mem _ h1 h2)
    have hq : t.order.val-1+(u.order.val-1+1)=(t ◂ u).order.val-1 := by
      simp only [order,PNat.add_coe]
      have ht0:=t.order.pos
      have hu0:=u.order.pos
      omega
    rwa [hq] at h3

theorem lift_eq_on_low {V : Type*} [AddCommMonoid V] [Module R V]
    (f g : FiniteRootedTree→V) (n : ℕ)
    (h : ∀ t,t.order.val≤n+1 → f t=g t) {x : TreeCombination R} (hx : x∈low R n) :
    lift R f x=lift R g x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,rfl⟩:=hx
    simp only [lift_atom]; exact h t ht
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | smul a x _ hx => simp only [map_smul,hx]

/-- Agreement through a finite order is invariant under simultaneous
translation of both extension operators by a scalar. -/
theorem transform_prefix {V : Type*} [AddCommMonoid V] [Module R V]
    (a : R) (f g : FiniteRootedTree→V) (p : ℕ)
    (h : ∀ t,t.order.val≤p → f t=g t) :
    ∀ t,t.order.val≤p → transform R a f t=transform R a g t := by
  intro t ht
  unfold transform
  apply lift_eq_on_low R f g (t.order.val-1)
  · intro u hu
    have hpos:=t.order.pos
    exact h u (by omega)
  · exact expand_mem R a t

variable {R}
variable {B : Type*} [CommSemiring B] [Algebra R B]

def algebraWeight (D : B→ₗ[R] B) : FiniteRootedTree→B
  | .leaf => 1
  | .butcherProduct t u => algebraWeight D t * D (algebraWeight D u)

theorem algebraWeight_rootedSum (D : B→ₗ[R] B) (t u : FiniteRootedTree) :
    algebraWeight D (t#u)=algebraWeight D t*algebraWeight D u := by
  induction u with
  | leaf => simp [algebraWeight]
  | butcherProduct v w hv hw => simp only [rootedSum,algebraWeight,hv,mul_assoc]

def algebraLift (D : B→ₗ[R] B) : TreeCombination R→ₗ[R] B :=
  lift R (algebraWeight D)

@[simp] theorem algebraLift_atom (D : B→ₗ[R] B) (t : FiniteRootedTree) :
    algebraLift D (atom R t)=algebraWeight D t := lift_atom R _ t

theorem algebraLift_join (D : B→ₗ[R] B) (x y : TreeCombination R) :
    algebraLift D (join R x y)=algebraLift D x*algebraLift D y := by
  change algebraLift D (join R x y)=LinearMap.mul R B (algebraLift D x) (algebraLift D y)
  apply lift_join_of_atoms R
  intro t u
  simp [algebraWeight_rootedSum]

theorem algebraLift_unary (D : B→ₗ[R] B) (x : TreeCombination R) :
    algebraLift D (unary R x)=D (algebraLift D x) := by
  change ((algebraLift D).comp (unary R)) x=(D.comp (algebraLift D)) x
  apply LinearMap.congr_fun
  apply hom_ext_atoms R
  intro t
  simp [algebraWeight]

theorem algebraLift_expand (D : B→ₗ[R] B) (a : R) (t : FiniteRootedTree) :
    algebraLift D (expand R a t)=algebraWeight (D+a • LinearMap.id) t := by
  induction t with
  | leaf => simp [algebraWeight]
  | butcherProduct t u ht hu =>
    simp only [expand,algebraLift_join,map_add,map_smul,algebraLift_unary,ht,hu,algebraWeight,
      LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply]
    rw [mul_add,Algebra.mul_smul_comm]

theorem transform_algebraOutput (D : B→ₗ[R] B) (out : B→ₗ[R] R) (a : R)
    (t : FiniteRootedTree) :
    transform R a (fun u=>out (algebraWeight D u)) t=
      out (algebraWeight (D+a • LinearMap.id) t) := by
  have h : lift R (fun u=>out (algebraWeight D u))=out.comp (algebraLift D) := by
    apply hom_ext_atoms R
    intro u
    simp
  rw [transform,h,LinearMap.comp_apply,algebraLift_expand]

theorem algebra_tableau_prefix_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : B→ₗ[R] B) (out : B→ₗ[R] R) (A : Matrix ι ι R) (b : ι→R) (p : ℕ) (a : R)
    (h : ∀ t,t.order.val≤p→b ⬝ᵥΦ t A=out (algebraWeight D t)) :
    ∀ t,t.order.val≤p→b ⬝ᵥΦ t (A+a • (1:Matrix ι ι R))=
       out (algebraWeight (D+a • LinearMap.id) t) := by
  intro t ht
  rw [←transform_tableau_output A b a t,←transform_algebraOutput D out a t]
  exact transform_prefix R a _ _ p h t ht

end
end RKResearch.Certified.FilteredShift
