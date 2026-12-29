module
public import RKCert.ReviewedNative.ProductCoverAssembly
public import RKCert.ReviewedNative.AlgebraSampling

@[expose] public section
namespace RKResearch.Certified.MultiproductSampler
open RKResearch FiniteRootedTree FilteredShift AlgebraSampling ProductCoverAssembly ProductDyadic LocalNormal
open scoped Matrix FiniteRootedTree BigOperators Polynomial Classical
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- A linear compression of coordinatewise products of a bounded
number of independently encoded factors. -/
def IsSampler {ι : Type*} (p : ℕ) (X : B→ₗ[K] (ι→K)) (E : (ι→K)→ₗ[K] B) : Prop :=
  ∀ l : List B,l.length≤p→E (l.map X).prod=l.prod

theorem product_filtered {r C : ℕ} {L : B→ₗ[K] (Fin r→K[X])}
    (hL : ∀ v,L v∈V r C 1) (l : List B) :
    (l.map L).prod∈V r C l.length := by
  induction l with
  | nil => exact V_one r C
  | cons v l ih =>
    simpa [List.map_cons,List.prod_cons,List.length_cons,Nat.add_comm] using
      V_mul r C 1 l.length (L v) (l.map L).prod (hL v) ih

theorem exists_cover_sections {C : Type*} [CommRing C] [Algebra K C]
    (U : Subalgebra K C) (f : U→ₐ[K] B) (hf : Function.Surjective f) :
    ∃ s : B→ₗ[K] U,∃ R : C→ₗ[K] U,
      (∀ v,f (s v)=v) ∧ ∀ u : U,R (U.val u)=u := by
  obtain ⟨s,hs⟩:=f.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  let ι := U.val.toLinearMap
  obtain ⟨R,hR⟩:=ι.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (show Function.Injective ι from Subtype.val_injective))
  exact ⟨s,R,fun v=>LinearMap.congr_fun hs v,fun u=>LinearMap.congr_fun hR u⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Finite-dimensional algebras with simple residue fields have
linear-size multiproduct samplers, independent of any extension
operator, for every number of factors up to m. -/
theorem exists_linear_sampler_of_simple_residues [Infinite K] [FiniteDimensional K B] [Nontrivial B]
    (h : ∀ I : MaximalSpectrum B,∃ z : B ⧸ I.asIdeal,
      Function.Surjective (Polynomial.aeval z : K[X]→ₐ[K] (B ⧸ I.asIdeal))) :
    ∃ c : ℕ,0<c ∧ ∀ m : ℕ,∃ X : B→ₗ[K] (Fin (c*(m+1))→K),
      ∃ E : (Fin (c*(m+1))→K)→ₗ[K] B,IsSampler m X E := by
  obtain ⟨N,r,hN,hr,M,hM,U,f,hf⟩:=exists_cover_of_simple_residues h
  let C (i : Fin r) := Curve (M i) N
  letI (i : Fin r) : FiniteDimensional K (C i) := (hM i).pow N |>.finite_quotient
  let ev (i : Fin r) : K[X]→ₐ[K] C i := Ideal.Quotient.mkₐ K _
  let e := productEval ev
  have he : Function.Surjective e := productEval_surjective ev (fun _=>Ideal.Quotient.mkₐ_surjective K _)
  obtain ⟨a,ha,L,hId,hL⟩:=exists_polynomial_lift r e he
  obtain ⟨s,R,hs,hR⟩:=exists_cover_sections U f hf
  let ι := U.val.toLinearMap
  let P := L.comp (ι.comp s)
  have hP (v : B) : P v∈V r a 1 := hL _
  let x := Infinite.natEmbedding K
  refine ⟨a*r,Nat.mul_pos ha hr,fun m=>?_⟩
  obtain ⟨T,hT⟩:=exists_reconstruct r a x x.injective ha e m
  let S := samples r a x m
  let X := S.toLinearMap.comp P
  let E := f.toLinearMap.comp (R.comp T)
  refine ⟨X,E,fun l hl=>?_⟩
  change f (R (T (l.map (fun v=>S (P v))).prod))=l.prod
  have hS : S (l.map P).prod=(l.map (fun v=>S (P v))).prod := by
    rw [map_list_prod,List.map_map]
    rfl
  rw [←hS,hT _ (V_mono r a hl (product_filtered hP l))]
  have hE : e (l.map P).prod=U.val (l.map s).prod := by
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    exact hId (ι (s v))
  rw [hE,show R (U.val (l.map s).prod)=(l.map s).prod from hR _]
  rw [map_list_prod,List.map_map]
  simp [Function.comp_def,hs]

theorem exists_linear_sampler [Infinite K] [PerfectField K] [FiniteDimensional K B] [Nontrivial B] :
    ∃ c : ℕ,0<c ∧ ∀ m : ℕ,∃ X : B→ₗ[K] (Fin (c*(m+1))→K),
      ∃ E : (Fin (c*(m+1))→K)→ₗ[K] B,IsSampler m X E :=
  exists_linear_sampler_of_simple_residues simple_residues_of_perfect

end
end RKResearch.Certified.MultiproductSampler
