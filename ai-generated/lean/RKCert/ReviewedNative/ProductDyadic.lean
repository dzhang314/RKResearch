module
public import RKCert.ReviewedNative.AlgebraCover
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace RKResearch.Certified.ProductDyadic
open RKResearch FiniteRootedTree FilteredShift DyadicSampling AlgebraSampling
open scoped Matrix FiniteRootedTree Polynomial Classical
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Coordinatewise polynomial filtration for finitely many sampling curves. -/
def V (r C m : ℕ) : Submodule K (Fin r→K[X]) :=
  Submodule.pi Set.univ (fun _=>UnivariateDyadic.V C m)

theorem mem_V {r C m : ℕ} {f : Fin r→K[X]} :
    f∈V r C m ↔ ∀ i, f i∈UnivariateDyadic.V C m := by
  simp [V,Submodule.mem_pi]

theorem V_mono (r C : ℕ) : Monotone (V (K:=K) r C) := by
  intro i j h f hf
  exact mem_V.mpr fun a=>UnivariateDyadic.V_mono C h (mem_V.mp hf a)

theorem V_one (r C : ℕ) : (1:Fin r→K[X])∈V r C 0 :=
  mem_V.mpr fun _=>UnivariateDyadic.V_one C

theorem V_mul (r C i j : ℕ) (u v : Fin r→K[X]) (hu : u∈V r C i) (hv : v∈V r C j) :
    u*v∈V r C (i+j) :=
  mem_V.mpr fun a=>UnivariateDyadic.V_mul C i j (u a) (v a) (mem_V.mp hu a) (mem_V.mp hv a)

/-- Each complete group of r successive samples visits every component
at the same scalar node. This indexing makes the grids literally nested. -/
def component {r C m : ℕ} (i : Fin ((C*r)*(m+1))) : Fin r :=
  ⟨i.val % r, Nat.mod_lt _ (by
    by_contra! h
    have hr : r=0 := by omega
    subst r
    simpa using i.isLt)⟩

def samples (r C : ℕ) (x : ℕ→K) (m : ℕ) :
    (Fin r→K[X])→ₐ[K] (Fin ((C*r)*(m+1))→K) where
  toFun f i := (f (component i)).eval (x (i.val/r))
  map_zero' := by funext i; simp
  map_one' := by funext i; simp
  map_add' := by intro f g; funext i; simp
  map_mul' := by intro f g; funext i; simp
  commutes' := by intro a; funext i; simp

theorem samples_nested (r C : ℕ) (x : ℕ→K) (m n : ℕ) (h : m≤n) (f : Fin r→K[X]) :
    restrictSample (C*r) h (samples r C x n f)=samples r C x m f := rfl

theorem samples_injective_on_V (r C : ℕ) (x : ℕ→K) (hx : Function.Injective x)
    (hC : 0<C) (m : ℕ) :
    Function.Injective ((samples r C x m).toLinearMap.comp (V r C m).subtype) := by
  intro f g h
  apply Subtype.ext
  funext a
  have hf : f.val a ∈ UnivariateDyadic.V C m := mem_V.mp f.property a
  have hg : g.val a ∈ UnivariateDyadic.V C m := mem_V.mp g.property a
  suffices hfg : (UnivariateDyadic.samples x C m).toLinearMap.comp (UnivariateDyadic.V C m).subtype ⟨f.val a,hf⟩ =
      (UnivariateDyadic.samples x C m).toLinearMap.comp (UnivariateDyadic.V C m).subtype ⟨g.val a,hg⟩ from
    congrArg Subtype.val (UnivariateDyadic.samples_injective_on_V x hx C hC m hfg)
  funext j
  let k : Fin (C*(m+1)*r) := finProdFinEquiv (j,a)
  let i : Fin ((C*r)*(m+1)) := Fin.cast (by ac_rfl) k
  have hi : i.val=a.val+r*j.val := rfl
  have hr : 0<r := Nat.zero_lt_of_lt a.isLt
  have hcomp : component i=a := by
    apply Fin.ext
    change i.val % r=a.val
    rw [hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]
  have hnode : i.val/r=j.val := by
    rw [hi,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt a.isLt,zero_add]
  have hh := congrFun h i
  change (f.val (component i)).eval (x (i.val/r))=
    (g.val (component i)).eval (x (i.val/r)) at hh
  rw [hcomp,hnode] at hh
  exact hh

theorem exists_reconstruct (r C : ℕ) (x : ℕ→K) (hx : Function.Injective x)
    (hC : 0<C) (e : (Fin r→K[X])→ₐ[K] B) (m : ℕ) :
    ∃ E : (Fin ((C*r)*(m+1))→K)→ₗ[K] B,∀ v∈V r C m,E (samples r C x m v)=e v := by
  let f := (samples r C x m).toLinearMap.comp (V r C m).subtype
  let g := f.leftInverse
  have hg := LinearMap.leftInverse_apply_of_inj (f:=f)
    (LinearMap.ker_eq_bot.mpr (samples_injective_on_V r C x hx hC m))
  refine ⟨e.toLinearMap.comp ((V r C m).subtype.comp g),?_⟩
  intro v hv
  change e ((g (f ⟨v,hv⟩)).val)=e v
  rw [hg]

theorem exists_polynomial_lift [FiniteDimensional K B] (r : ℕ)
    (e : (Fin r→K[X])→ₐ[K] B) (he : Function.Surjective e) :
    ∃ C : ℕ,0<C ∧ ∃ L : B→ₗ[K] (Fin r→K[X]),
      (∀ v,e (L v)=v) ∧ ∀ v,L v∈V r C 1 := by
  let b := Module.finBasis K B
  choose f hf using fun i=>he (b i)
  let L : B→ₗ[K] (Fin r→K[X]) := b.constr K f
  let C := 1+Finset.univ.sup (fun i=>Finset.univ.sup (fun j=>(f i j).natDegree))
  have hL : e.toLinearMap.comp L=LinearMap.id := by
    apply b.ext
    intro i
    change e (L (b i))=b i
    rw [show L (b i)=f i by exact b.constr_basis K f i]
    exact hf i
  refine ⟨C,by dsimp [C]; omega,L,fun v=>LinearMap.congr_fun hL v,?_⟩
  intro v
  rw [←b.sum_repr v,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [map_smul,show L (b i)=f i by exact b.constr_basis K f i]
  apply Submodule.smul_mem
  apply mem_V.mpr
  intro j
  rw [UnivariateDyadic.V,Polynomial.mem_degreeLE,Nat.mul_one]
  refine Polynomial.degree_le_natDegree.trans ?_
  have h1 : (f i j).natDegree≤Finset.univ.sup (fun j=>(f i j).natDegree) :=
    Finset.le_sup (f:=fun j=>(f i j).natDegree) (Finset.mem_univ j)
  have h2 := Finset.le_sup (f:=fun i=>Finset.univ.sup (fun j=>(f i j).natDegree)) hi
  exact_mod_cast h1.trans (h2.trans (by dsimp [C]; omega))

/-- A finite family of polynomial curves with a surjective evaluation
has the same linear / quasi-linear bounds as one curve. -/
theorem exists_sdirk_uniform [Infinite K] [FiniteDimensional K B] (r : ℕ) (hr : 0<r)
    (e : (Fin r→K[X])→ₐ[K] B) (he : Function.Surjective e) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (a : K) (k : ℕ),
      ∃ A : Matrix (Fin (c*(2^(k+1)*(k+1)+2))) (Fin (c*(2^(k+1)*(k+1)+2))) K,
        (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
        (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨C,hC,L,hId,hL⟩:=exists_polynomial_lift r e he
  let x := Infinite.natEmbedding K
  choose E hE using fun m=>exists_reconstruct r C x x.injective hC e m
  refine ⟨C*r,Nat.mul_pos hC hr,fun D a k=>?_⟩
  exact exists_sdirk_dyadic (C*r) k e (L.comp (D-a • LinearMap.id)) D a
    (samples r C x) E (samples_nested r C x)
    (fun v=>hId ((D-a • LinearMap.id : B→ₗ[K] B) v))
    (V r C) (V_mono r C) (V_one r C) (V_mul r C) (fun v=>hL _) hE

theorem exists_rk_uniform [Infinite K] [FiniteDimensional K B] (r : ℕ) (hr : 0<r)
    (e : (Fin r→K[X])→ₐ[K] B) (he : Function.Surjective e) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        ∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t) := by
  obtain ⟨C,hC,L,hId,hL⟩:=exists_polynomial_lift r e he
  let x := Infinite.natEmbedding K
  refine ⟨C*r,Nat.mul_pos hC hr,fun D p hp=>?_⟩
  obtain ⟨E,hE⟩:=exists_reconstruct r C x x.injective hC e (p-1)
  let S := samples r C x (p-1)
  let L' := L.comp D
  let X := S.toLinearMap.comp L'
  have h : ∀ t,t.order.val≤p→E (sampleWeight D X t)=algebraWeight D t :=
    filtered_reconstruction e L' D S E (fun v=>hId (D v))
      (V r C) (V_mono r C) (V_one r C) (V_mul r C) (fun v=>hL (D v)) p hE
  have hsize : (C*r)*(p-1+1)=(C*r)*p := by congr 1; omega
  rw [←hsize]
  exact ⟨sampleMatrix X E,fun out=>⟨sampleOutput out E,
    fun t ht=>sample_tableau_elementary D out X E p h t ht⟩⟩


section Product
variable {r : ℕ} {F : Fin r→Type*} [∀ i,CommRing (F i)] [∀ i,Algebra K (F i)]

/-- Coordinatewise surjective evaluations give a surjective evaluation
from a product of polynomial algebras. -/
def productEval (e : ∀ i,K[X]→ₐ[K] F i) :
    (Fin r→K[X])→ₐ[K] (∀ i,F i) :=
  AlgHom.pi fun i=>(e i).comp (Pi.evalAlgHom K (fun _=>K[X]) i)

theorem productEval_surjective (e : ∀ i,K[X]→ₐ[K] F i)
    (he : ∀ i,Function.Surjective (e i)) : Function.Surjective (productEval e) := by
  intro v
  choose w hw using fun i=>he i (v i)
  exact ⟨w,funext hw⟩

/-- A quotient of a subalgebra of a finite product of monogenic algebras
admits uniformly quasi-linear triangular realizations. -/
theorem exists_sdirk_of_product_cover [Infinite K] [∀ i,FiniteDimensional K (F i)]
    (hr : 0<r) (e : ∀ i,K[X]→ₐ[K] F i) (he : ∀ i,Function.Surjective (e i))
    (U : Subalgebra K (∀ i,F i)) (f : U→ₐ[K] B) (hf : Function.Surjective f) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (a : K) (k : ℕ),
      ∃ A : Matrix (Fin (c*(2^(k+1)*(k+1)+2))) (Fin (c*(2^(k+1)*(k+1)+2))) K,
        (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
        (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨c,hc,h⟩:=exists_sdirk_uniform r hr (productEval e) (productEval_surjective e he)
  refine ⟨c,hc,fun D a k=>?_⟩
  obtain ⟨E,q,hq⟩:=AlgebraCover.exists_cover_model U f hf D
  obtain ⟨A,hA,hd,hout⟩:=h E a k
  refine ⟨A,hA,hd,fun p hp out=>?_⟩
  obtain ⟨b,hb⟩:=hout p hp (out.comp q)
  exact ⟨b,fun t ht=>by rw [hb t ht,LinearMap.comp_apply,hq t]⟩

theorem exists_rk_of_product_cover [Infinite K] [∀ i,FiniteDimensional K (F i)]
    (hr : 0<r) (e : ∀ i,K[X]→ₐ[K] F i) (he : ∀ i,Function.Surjective (e i))
    (U : Subalgebra K (∀ i,F i)) (f : U→ₐ[K] B) (hf : Function.Surjective f) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        ∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t) := by
  obtain ⟨c,hc,h⟩:=exists_rk_uniform r hr (productEval e) (productEval_surjective e he)
  refine ⟨c,hc,fun D p hp=>?_⟩
  obtain ⟨E,q,hq⟩:=AlgebraCover.exists_cover_model U f hf D
  obtain ⟨A,hout⟩:=h E p hp
  refine ⟨A,fun out=>?_⟩
  obtain ⟨b,hb⟩:=hout (out.comp q)
  exact ⟨b,fun t ht=>by rw [hb t ht,LinearMap.comp_apply,hq t]⟩

end Product

end
end RKResearch.Certified.ProductDyadic
