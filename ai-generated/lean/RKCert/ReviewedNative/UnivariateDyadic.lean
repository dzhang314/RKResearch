module
public import RKCert.ReviewedNative.DyadicSampling
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
namespace RKResearch.Certified.UnivariateDyadic
open RKResearch FiniteRootedTree FilteredShift DyadicSampling Polynomial
open scoped Matrix FiniteRootedTree Polynomial Classical
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Degree filtration with a fixed linear degree cost per extension. -/
def V (C m : ℕ) : Submodule K K[X] := degreeLE K (C*m : ℕ)

theorem V_mono (C : ℕ) : Monotone (V (K:=K) C) := by
  intro i j h
  apply degreeLE_mono
  exact_mod_cast Nat.mul_le_mul_left C h

theorem V_one (C : ℕ) : (1:K[X])∈V C 0 := by
  rw [V,mem_degreeLE,degree_one]
  simp

theorem V_mul (C i j : ℕ) (u v : K[X]) (hu : u∈V C i) (hv : v∈V C j) :
    u*v∈V C (i+j) := by
  rw [V,mem_degreeLE] at hu hv ⊢
  refine (degree_mul_le u v).trans ?_
  rw [Nat.mul_add,Nat.cast_add]
  exact add_le_add hu hv

/-- Samples on a fixed infinite list of field elements, nested by
literal initial segments. -/
def samples (x : ℕ→K) (C m : ℕ) : K[X]→ₐ[K] (Fin (C*(m+1))→K) :=
  { toFun := fun f i=>f.eval (x i.val)
    map_zero' := by funext i; simp
    map_one' := by funext i; simp
    map_add' := by intro a b; funext i; simp
    map_mul' := by intro a b; funext i; simp
    commutes' := by intro a; funext i; simp }

theorem samples_nested (x : ℕ→K) (C m n : ℕ) (h : m≤n) (f : K[X]) :
    restrictSample C h (samples x C n f)=samples x C m f := rfl

theorem samples_injective_on_V (x : ℕ→K) (hx : Function.Injective x)
    (C : ℕ) (hC : 0<C) (m : ℕ) :
    Function.Injective ((samples x C m).toLinearMap.comp (V C m).subtype) := by
  intro a b h
  apply Subtype.ext
  have ha : (a : K[X]).natDegree≤C*m := by
    have h := mem_degreeLE.mp a.property
    simpa [natDegree_le_iff_degree_le] using h
  have hb : (b : K[X]).natDegree≤C*m := by
    have h := mem_degreeLE.mp b.property
    simpa [natDegree_le_iff_degree_le] using h
  apply eq_of_natDegree_lt_card_of_eval_eq _ _
    (f:=fun i : Fin (C*(m+1))=>x i.val) (hx.comp Fin.val_injective)
  · intro i
    exact congrFun h i
  · simp only [Fintype.card_fin,Nat.mul_succ]
    omega

/-- Interpolation followed by evaluation in the reference algebra
gives a linear reconstruction for every bounded-degree polynomial. -/
theorem exists_reconstruct (x : ℕ→K) (hx : Function.Injective x)
    (C : ℕ) (hC : 0<C) (e : K[X]→ₐ[K] B) (m : ℕ) :
    ∃ E : (Fin (C*(m+1))→K)→ₗ[K] B,
      ∀ v∈V C m,E (samples x C m v)=e v := by
  let f := (samples x C m).toLinearMap.comp (V C m).subtype
  let g := f.leftInverse
  have hg := LinearMap.leftInverse_apply_of_inj (f:=f)
    (LinearMap.ker_eq_bot.mpr (samples_injective_on_V x hx C hC m))
  refine ⟨e.toLinearMap.comp ((V C m).subtype.comp g),?_⟩
  intro v hv
  change e ((g (f ⟨v,hv⟩)).val)=e v
  rw [hg]

/-- A fixed polynomial lift of extension of degree ≤ C admits a
quasi-linear-width explicit prefix realization over an infinite field.
No separability hypothesis is used. -/
theorem exists_erk_univariate [Infinite K] (C k : ℕ) (hC : 0<C)
    (e : K[X]→ₐ[K] B) (L : B→ₗ[K] K[X]) (D : B→ₗ[K] B)
    (hD : ∀ v,e (L v)=D v) (hL : ∀ v,L v∈V C 1) :
    ∃ A : Matrix (Fin (C*(2^(k+1)*(k+1)+2))) (Fin (C*(2^(k+1)*(k+1)+2))) K,
      (∀ i j,i≤j→A i j=0) ∧
      (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
        b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  let x := Infinite.natEmbedding K
  choose E hE using fun m=>exists_reconstruct x x.injective C hC e m
  exact exists_erk_dyadic C k e L D (samples x C) E (samples_nested x C) hD
    (V C) (V_mono C) (V_one C) (V_mul C) hL hE

/-- A surjective polynomial evaluation onto a finite-dimensional algebra
admits a bounded-degree linear lift of every linear extension map. -/
theorem exists_polynomial_lift [FiniteDimensional K B] (e : K[X]→ₐ[K] B)
    (he : Function.Surjective e) (D : B→ₗ[K] B) :
    ∃ C : ℕ,0<C ∧ ∃ L : B→ₗ[K] K[X],
      (∀ v,e (L v)=D v) ∧ ∀ v,L v∈V C 1 := by
  let b := Module.finBasis K B
  choose f hf using fun i=>he (D (b i))
  let L : B→ₗ[K] K[X] := b.constr K f
  let C := 1+Finset.univ.sup (fun i=>(f i).natDegree)
  have hL : e.toLinearMap.comp L=D := by
    apply b.ext
    intro i
    change e (L (b i))=D (b i)
    rw [show L (b i)=f i by exact b.constr_basis K f i]
    exact hf i
  refine ⟨C,by dsimp [C]; omega,L,fun v=>LinearMap.congr_fun hL v,?_⟩
  intro v
  rw [←b.sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul,show L (b i)=f i by exact b.constr_basis K f i]
  apply Submodule.smul_mem
  rw [V,mem_degreeLE,Nat.mul_one]
  refine degree_le_natDegree.trans ?_
  exact_mod_cast (Finset.le_sup (f:=fun i=>(f i).natDegree) hi).trans (by dsimp [C]; omega)

/-- Monogenic finite algebras over *any* infinite field have the
quasi-linear triangular width bound. The constant is independent of
the dyadic prefix length. -/
theorem exists_erk_monogenic [Infinite K] [FiniteDimensional K B]
    (e : K[X]→ₐ[K] B) (he : Function.Surjective e) (D : B→ₗ[K] B) :
    ∃ C : ℕ, 0<C ∧ ∀ k : ℕ,
      ∃ A : Matrix (Fin (C*(2^(k+1)*(k+1)+2))) (Fin (C*(2^(k+1)*(k+1)+2))) K,
        (∀ i j,i≤j→A i j=0) ∧
        (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨C,hC,L,hD,hL⟩:=exists_polynomial_lift e he D
  exact ⟨C,hC,fun k=>exists_erk_univariate C k hC e L D hD hL⟩

/-- The constant can be fixed for the algebra, simultaneously for all
extension operators and every prescribed common diagonal. -/
theorem exists_sdirk_monogenic_uniform [Infinite K] [FiniteDimensional K B]
    (e : K[X]→ₐ[K] B) (he : Function.Surjective e) :
    ∃ C : ℕ,0<C ∧ ∀ (D : B→ₗ[K] B) (a : K) (k : ℕ),
      ∃ A : Matrix (Fin (C*(2^(k+1)*(k+1)+2))) (Fin (C*(2^(k+1)*(k+1)+2))) K,
        (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
        (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨C,hC,L,hId,hL⟩:=exists_polynomial_lift e he LinearMap.id
  let x := Infinite.natEmbedding K
  choose E hE using fun m=>exists_reconstruct x x.injective C hC e m
  refine ⟨C,hC,fun D a k=>?_⟩
  exact exists_sdirk_dyadic C k e (L.comp (D-a • LinearMap.id)) D a
    (samples x C) E (samples_nested x C) (fun v=>hId ((D-a • LinearMap.id : B→ₗ[K] B) v))
    (V C) (V_mono C) (V_one C) (V_mul C) (fun v=>hL _) hE

end
end RKResearch.Certified.UnivariateDyadic
