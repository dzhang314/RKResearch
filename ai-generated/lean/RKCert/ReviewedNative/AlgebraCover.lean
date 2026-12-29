module
public import RKCert.ReviewedNative.UnivariateDyadic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
namespace RKResearch.Certified.AlgebraCover
open RKResearch FiniteRootedTree FilteredShift UnivariateDyadic
open scoped Matrix FiniteRootedTree Polynomial Classical
noncomputable section
variable {K B C : Type*} [Field K] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]

/-- Algebra maps intertwining extension operators preserve every
rooted-tree weight. -/
theorem map_algebraWeight (f : B→ₐ[K] C) (D : B→ₗ[K] B) (E : C→ₗ[K] C)
    (h : ∀ v,f (D v)=E (f v)) (t : FiniteRootedTree) :
    f (algebraWeight D t)=algebraWeight E t := by
  induction t with
  | leaf => exact map_one f
  | butcherProduct t u ht hu =>
    change f (algebraWeight D t * D (algebraWeight D u))=
      algebraWeight E t * E (algebraWeight E u)
    rw [map_mul,ht,h,hu]

/-- A quotient of a subalgebra inherits the finite-prefix constructions
of the ambient algebra. The lifted extension and observation map are
independent of the particular rooted tree. -/
theorem exists_cover_model (U : Subalgebra K C) (f : U→ₐ[K] B)
    (hf : Function.Surjective f) (D : B→ₗ[K] B) :
    ∃ E : C→ₗ[K] C,∃ q : C→ₗ[K] B,∀ t : FiniteRootedTree,
      q (algebraWeight E t)=algebraWeight D t := by
  obtain ⟨s,hs⟩:=f.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  let ι := U.val.toLinearMap
  obtain ⟨r,hr⟩:=ι.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective ι from Subtype.val_injective))
  let G : U→ₗ[K] U := s.comp (D.comp f.toLinearMap)
  let E : C→ₗ[K] C := ι.comp (G.comp r)
  let q : C→ₗ[K] B := f.toLinearMap.comp r
  have hG : ∀ v,f (G v)=D (f v) := by
    intro v
    exact LinearMap.congr_fun hs (D (f v))
  have hE : ∀ v : U,U.val (G v)=E (U.val v) := by
    intro v
    have hh : r (U.val v)=v := LinearMap.congr_fun hr v
    change U.val (G v)=U.val (G (r (U.val v)))
    rw [hh]
  refine ⟨E,q,fun t=>?_⟩
  rw [←map_algebraWeight U.val G E hE t]
  change f (r (U.val (algebraWeight G t)))=algebraWeight D t
  have hh : r (U.val (algebraWeight G t))=algebraWeight G t :=
    LinearMap.congr_fun hr _
  rw [hh,map_algebraWeight f G D hG]

/-- Every algebra with a finite monogenic cover inherits a uniform
quasi-linear width certificate for all extension operators, output
functionals and prescribed common diagonals. -/
theorem exists_sdirk_of_monogenic_cover [Infinite K] [FiniteDimensional K C]
    (e : K[X]→ₐ[K] C) (he : Function.Surjective e)
    (U : Subalgebra K C) (f : U→ₐ[K] B) (hf : Function.Surjective f) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (a : K) (k : ℕ),
      ∃ A : Matrix (Fin (c*(2^(k+1)*(k+1)+2))) (Fin (c*(2^(k+1)*(k+1)+2))) K,
        (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
        (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t)) := by
  obtain ⟨c,hc,h⟩:=exists_sdirk_monogenic_uniform e he
  refine ⟨c,hc,fun D a k=>?_⟩
  obtain ⟨E,q,hq⟩:=exists_cover_model U f hf D
  obtain ⟨A,hA,hd,hout⟩:=h E a k
  refine ⟨A,hA,hd,fun p hp out=>?_⟩
  obtain ⟨b,hb⟩:=hout p hp (out.comp q)
  refine ⟨b,fun t ht=>?_⟩
  rw [hb t ht,LinearMap.comp_apply,hq t]

open AlgebraSampling in
/-- Unrestricted sampling needs just one sampling block, hence linear
width. The constant is uniform in the extension and output maps. -/
theorem exists_rk_monogenic_uniform [Infinite K] [FiniteDimensional K C]
    (e : K[X]→ₐ[K] C) (he : Function.Surjective e) :
    ∃ c : ℕ,0<c ∧ ∀ (D : C→ₗ[K] C) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        ∀ out : C→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t) := by
  obtain ⟨c,hc,L,hId,hL⟩:=exists_polynomial_lift e he LinearMap.id
  let x := Infinite.natEmbedding K
  refine ⟨c,hc,fun D p hp=>?_⟩
  obtain ⟨E,hE⟩:=exists_reconstruct x x.injective c hc e (p-1)
  let S := samples x c (p-1)
  let L' := L.comp D
  let X := S.toLinearMap.comp L'
  have h : ∀ t,t.order.val≤p→E (sampleWeight D X t)=algebraWeight D t :=
    filtered_reconstruction e L' D S E (fun v=>hId (D v))
      (V c) (V_mono c) (V_one c) (V_mul c) (fun v=>hL (D v)) p hE
  have hsize : c*(p-1+1)=c*p := by congr 1; omega
  rw [←hsize]
  exact ⟨sampleMatrix X E,fun out=>⟨sampleOutput out E,
    fun t ht=>sample_tableau_elementary D out X E p h t ht⟩⟩

/-- A monogenic cover also transfers the unrestricted linear-width
bound, uniformly in the algebra's extension and output. -/
theorem exists_rk_of_monogenic_cover [Infinite K] [FiniteDimensional K C]
    (e : K[X]→ₐ[K] C) (he : Function.Surjective e)
    (U : Subalgebra K C) (f : U→ₐ[K] B) (hf : Function.Surjective f) :
    ∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        ∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t) := by
  obtain ⟨c,hc,h⟩:=exists_rk_monogenic_uniform e he
  refine ⟨c,hc,fun D p hp=>?_⟩
  obtain ⟨E,q,hq⟩:=exists_cover_model U f hf D
  obtain ⟨A,hout⟩:=h E p hp
  refine ⟨A,fun out=>?_⟩
  obtain ⟨b,hb⟩:=hout (out.comp q)
  refine ⟨b,fun t ht=>?_⟩
  rw [hb t ht,LinearMap.comp_apply,hq t]

end
end RKResearch.Certified.AlgebraCover
