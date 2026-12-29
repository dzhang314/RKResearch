module
public import RKCert.ReviewedNative.ProductDyadic
public import RKCert.ReviewedNative.LocalNormal
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Perfect

@[expose] public section
namespace RKResearch.Certified.ProductCoverAssembly
open RKResearch FiniteRootedTree FilteredShift ProductDyadic LocalNormal
open scoped Matrix FiniteRootedTree Polynomial Classical
noncomputable section
variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Assemble local covers by taking the product of the subalgebras,
then combining their quotient maps. The component indices may vary
with the local factor. -/
theorem exists_product_cover {I : Type*} {J : I→Type*} {L : I→Type*}
    {F : ∀ i,J i→Type*}
    [∀ i,CommRing (L i)] [∀ i,Algebra K (L i)]
    [∀ i j,CommRing (F i j)] [∀ i j,Algebra K (F i j)]
    (e : B≃ₐ[K] (∀ i,L i))
    (U : ∀ i,Subalgebra K (∀ j,F i j))
    (f : ∀ i,U i→ₐ[K] L i) (hf : ∀ i,Function.Surjective (f i)) :
    ∃ V : Subalgebra K (∀ k : Sigma J,F k.1 k.2),∃ g : V→ₐ[K] B,Function.Surjective g := by
  let V : Subalgebra K (∀ k : Sigma J,F k.1 k.2) :=
    { carrier := {x | ∀ i,(fun j=>x ⟨i,j⟩)∈U i}
      zero_mem' := fun i=>(U i).zero_mem
      add_mem' := fun hx hy i=>(U i).add_mem (hx i) (hy i)
      one_mem' := fun i=>(U i).one_mem
      mul_mem' := fun hx hy i=>(U i).mul_mem (hx i) (hy i)
      algebraMap_mem' := fun a i=>(U i).algebraMap_mem a }
  let q (i : I) : V→ₐ[K] U i :=
    { toFun := fun v=>⟨fun j=>v.val ⟨i,j⟩,v.property i⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _=>rfl
      map_mul' := fun _ _=>rfl
      commutes' := fun _=>rfl }
  let g := e.symm.toAlgHom.comp (AlgHom.pi fun i=>(f i).comp (q i))
  refine ⟨V,g,?_⟩
  intro b
  choose v hv using fun i=>hf i (e b i)
  let w : V := ⟨fun k=>(v k.1).val k.2,fun i=>(v i).property⟩
  refine ⟨w,e.injective ?_⟩
  change e (e.symm ((AlgHom.pi fun i=>(f i).comp (q i)) w))=e b
  rw [AlgEquiv.apply_symm_apply]
  exact funext hv

/-- Reindex any nonempty finite product of monogenic algebras by Fin,
preserving the quotient-of-subalgebra relationship. -/
theorem finite_product_cover_to_fin {I : Type*} [Fintype I] [Nonempty I]
    {F : I→Type*} [∀ i,CommRing (F i)] [∀ i,Algebra K (F i)]
    (U : Subalgebra K (∀ i,F i)) (f : U→ₐ[K] B) (hf : Function.Surjective f) :
    ∃ V : Subalgebra K (∀ j : Fin (Fintype.card I),F ((Fintype.equivFin I).symm j)),
      ∃ g : V→ₐ[K] B,Function.Surjective g := by
  let e := (AlgEquiv.piCongrLeft K F (Fintype.equivFin I).symm).symm
  let V := U.map e.toAlgHom
  let q := U.equivMapOfInjective e.toAlgHom e.injective
  exact ⟨V,f.comp q.symm.toAlgHom,hf.comp q.symm.surjective⟩

/-- A finite product of local quotients with simple residue fields
is a quotient of a subalgebra of a finite product of curves. -/
theorem exists_cover_of_local_factors [Infinite K]
    {I : Type*} [Fintype I] [Nonempty I]
    {L : I→Type*} [∀ i,CommRing (L i)] [∀ i,Algebra K (L i)]
    [∀ i,FiniteDimensional K (L i)]
    (e : B≃ₐ[K] (∀ i,L i))
    (J : ∀ i,Ideal (L i)) [∀ i,(J i).IsMaximal]
    (N : ℕ) (hN : 0<N) (hJ : ∀ i,(J i)^N=⊥)
    (z : ∀ i,L i)
    (hz : ∀ i,Function.Surjective (Polynomial.aeval ((Ideal.Quotient.mk (J i)) (z i)) :
      K[X]→ₐ[K] (L i ⧸ J i))) :
    ∃ r : ℕ,0<r ∧ ∃ M : Fin r→K[X],(∀ j,(M j).Monic) ∧
      ∃ U : Subalgebra K (∀ j,Curve (M j) N),∃ f : U→ₐ[K] B,Function.Surjective f := by
  classical
  choose M hM U f hf using fun i=>exists_cover_of_nilpotent_maximal (J i) N (hJ i) (z i) (hz i)
  let T (i : I) := Fin (Module.finrank K (L i))→Fin N
  let F (k : Sigma T) := Curve (M k.1) N
  letI : ∀ k : Sigma T,FiniteDimensional K (F k) := fun k=>(hM k.1).pow N |>.finite_quotient
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  letI : Nonempty (Sigma T) := ⟨⟨Classical.choice inferInstance,fun _=>⟨0,hN⟩⟩⟩
  obtain ⟨V,g,hg⟩:=exists_product_cover (F:=fun i _=>Curve (M i) N) e U f hf
  obtain ⟨W,q,hq⟩:=finite_product_cover_to_fin (I:=Sigma T) (F:=F) V g hg
  let r := Fintype.card (Sigma T)
  exact ⟨r,Fintype.card_pos,fun j=>M ((Fintype.equivFin (Sigma T)).symm j).1,
    fun j=>hM _,W,q,hq⟩


set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
/-- Artinian decomposition makes the local cover argument apply to
every nonzero finite algebra whose maximal residue fields are simple.
No separability assumption enters the construction itself. -/
theorem exists_cover_of_simple_residues [Infinite K] [FiniteDimensional K B] [Nontrivial B]
    (h : ∀ I : MaximalSpectrum B,∃ z : B ⧸ I.asIdeal,
      Function.Surjective (Polynomial.aeval z : K[X]→ₐ[K] (B ⧸ I.asIdeal))) :
    ∃ N r : ℕ,0<N ∧ 0<r ∧ ∃ M : Fin r→K[X],(∀ j,(M j).Monic) ∧
      ∃ U : Subalgebra K (∀ j,Curve (M j) N),∃ f : U→ₐ[K] B,Function.Surjective f := by
  classical
  letI : IsArtinianRing B := IsArtinianRing.of_finite K B
  letI : IsNoetherianRing B := IsNoetherianRing.of_finite K B
  obtain ⟨n,hn⟩ := Ideal.exists_radical_pow_le_of_fg (⊥ : Ideal B) (IsNoetherian.noetherian _)
  let N := n+1
  have hN : 0<N := by dsimp [N]; omega
  have hnil : nilradical B ^ N=⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (show n≤N by dsimp [N]; omega)).trans hn)
  let I := MaximalSpectrum B
  letI : Fintype I := Fintype.ofFinite I
  letI : Nonempty I := by
    obtain ⟨m,hm⟩:=Ideal.exists_maximal B
    exact ⟨⟨m,hm⟩⟩
  let L (i : I) := B ⧸ i.asIdeal^N
  let q (i : I) : L i→ₐ[K] (B ⧸ i.asIdeal) :=
    Ideal.Quotient.factorₐ K (Ideal.pow_le_self hN.ne')
  have hq (i : I) : Function.Surjective (q i) :=
    Ideal.Quotient.factor_surjective (Ideal.pow_le_self hN.ne')
  let J (i : I) := RingHom.ker (q i).toRingHom
  letI (i : I) : (J i).IsMaximal := by
    letI : Field (B ⧸ i.asIdeal) := Ideal.Quotient.field _
    exact RingHom.ker_isMaximal_of_surjective (q i).toRingHom (hq i)
  have hJ (i : I) : (J i)^N=⊥ := by
    have hj : J i=Ideal.map (Ideal.Quotient.mk (i.asIdeal^N)) i.asIdeal := by
      have hk : i.asIdeal^N ≤ RingHom.ker (Ideal.Quotient.mk i.asIdeal) := by
        rw [Ideal.mk_ker]
        exact Ideal.pow_le_self hN.ne'
      have hkk := Ideal.ker_quotient_lift (Ideal.Quotient.mk i.asIdeal) hk
      rw [Ideal.mk_ker] at hkk
      exact hkk
    rw [hj,←Ideal.map_pow,Ideal.map_quotient_self]
  letI (i : I) : FiniteDimensional K (L i) :=
    FiniteDimensional.of_surjective (Ideal.Quotient.mkₐ K (i.asIdeal^N)).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K _)
  let e : B≃ₐ[K] (∀ i : I,L i) :=
    ((AlgEquiv.quotientBot B B).symm.trans
      ((Ideal.quotientEquivAlgOfEq B hnil.symm).trans
        (IsArtinianRing.quotNilradicalPowEquivPi B N))).restrictScalars K
  choose t ht using h
  choose z hz using fun i=>hq i (t i)
  have hzs (i : I) : Function.Surjective (Polynomial.aeval ((Ideal.Quotient.mk (J i)) (z i)) :
      K[X]→ₐ[K] (L i ⧸ J i)) := by
    intro b
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p,hp⟩ := ht i (q i u)
    refine ⟨p,?_⟩
    have he : (Polynomial.aeval (z i)) p-u∈J i := by
      change q i ((Polynomial.aeval (z i)) p-u)=0
      rw [map_sub,←Polynomial.aeval_algHom_apply (q i),hz i,hp,sub_self]
    calc
      (Polynomial.aeval (Ideal.Quotient.mk (J i) (z i))) p =
        Ideal.Quotient.mk (J i) ((Polynomial.aeval (z i)) p) :=
          Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K (J i)) _ _
      _ = Ideal.Quotient.mk (J i) u := Ideal.Quotient.eq.mpr he
  obtain ⟨r,hr,M,hM,U,f,hf⟩:=exists_cover_of_local_factors e J N hN hJ z hzs
  exact ⟨N,r,hN,hr,M,hM,U,f,hf⟩

/-- Uniform linear unrestricted width and quasi-linear triangular width
for every finite algebra with simple residue fields. -/
theorem exists_bounds_of_simple_residues [Infinite K] [FiniteDimensional K B] [Nontrivial B]
    (h : ∀ I : MaximalSpectrum B,∃ z : B ⧸ I.asIdeal,
      Function.Surjective (Polynomial.aeval z : K[X]→ₐ[K] (B ⧸ I.asIdeal))) :
    (∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        ∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t)) ∧
    (∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (a : K) (k : ℕ),
      ∃ A : Matrix (Fin (c*(2^(k+1)*(k+1)+2))) (Fin (c*(2^(k+1)*(k+1)+2))) K,
        (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
        (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t))) := by
  obtain ⟨N,r,hN,hr,M,hM,U,f,hf⟩:=exists_cover_of_simple_residues h
  let F (i : Fin r) := Curve (M i) N
  letI : ∀ i : Fin r,FiniteDimensional K (F i) := fun i=>(hM i).pow N |>.finite_quotient
  let e (i : Fin r) : K[X]→ₐ[K] F i := Ideal.Quotient.mkₐ K _
  have he (i : Fin r) : Function.Surjective (e i) := Ideal.Quotient.mkₐ_surjective K _
  exact ⟨exists_rk_of_product_cover (F:=F) hr e he U f hf,
    exists_sdirk_of_product_cover (F:=F) hr e he U f hf⟩


/-- Over a perfect field, finite residue field extensions are separable
and hence simple by the primitive element theorem. -/
theorem simple_residues_of_perfect [PerfectField K] [FiniteDimensional K B]
    (I : MaximalSpectrum B) :
    ∃ z : B ⧸ I.asIdeal,Function.Surjective
      (Polynomial.aeval z : K[X]→ₐ[K] (B ⧸ I.asIdeal)) := by
  letI : Field (B ⧸ I.asIdeal) := Ideal.Quotient.field _
  letI : FiniteDimensional K (B ⧸ I.asIdeal) :=
    FiniteDimensional.of_surjective (Ideal.Quotient.mkₐ K I.asIdeal).toLinearMap
      (Ideal.Quotient.mkₐ_surjective K _)
  obtain ⟨z,hz⟩:=Field.exists_primitive_element K (B ⧸ I.asIdeal)
  refine ⟨z,(AlgHom.range_eq_top _).mp ?_⟩
  have ha : IsAlgebraic K z := (IsIntegral.of_finite K z).isAlgebraic
  rw [←Algebra.adjoin_singleton_eq_range_aeval,
    ←IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha,hz]
  rfl

/-- Every finite-dimensional commutative algebra over an infinite
perfect field has a uniform linear-width unrestricted simulator and
a quasi-linear-width simulator with any prescribed common diagonal. -/
theorem exists_bounds_over_perfect [Infinite K] [PerfectField K] [FiniteDimensional K B]
    [Nontrivial B] :
    (∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (p : ℕ),0<p →
      ∃ A : Matrix (Fin (c*p)) (Fin (c*p)) K,
        ∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t)) ∧
    (∃ c : ℕ,0<c ∧ ∀ (D : B→ₗ[K] B) (a : K) (k : ℕ),
      ∃ A : Matrix (Fin (c*(2^(k+1)*(k+1)+2))) (Fin (c*(2^(k+1)*(k+1)+2))) K,
        (∀ i j,i<j→A i j=0) ∧ (∀ i,A i i=a) ∧
        (∀ p≤2^(k+1),∀ out : B→ₗ[K] K,∃ b,∀ t : FiniteRootedTree,t.order.val≤p→
          b ⬝ᵥΦ t A=out (algebraWeight D t))) :=
  exists_bounds_of_simple_residues (K:=K) (B:=B) simple_residues_of_perfect

end
end RKResearch.Certified.ProductCoverAssembly
