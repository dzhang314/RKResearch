module

public import RKCert.ReviewedNative.Chronological.RationalScalarCofactorBound
public import RKCert.ReviewedNative.Chronological.AnchoredChainEndpoints
import Lean.Elab.Tactic.Omega

public section

/-! # The scalar cofactor charge for the actual guarded first-deficient chain

Once the entire guarded rational kernel is a line with a primitive
polynomial final profile, both actual endpoint losses and every
exceptional nonzero sample constrain that profile's degree. This
does not construct the scalar profile or continue the suffix. -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

private theorem constant_seed_rational_onto
    {K α β γ : Type*} [Field K] [Fintype β] [Fintype γ] [DecidableEq γ]
    (A : Matrix α β K[X]) (seed : γ ↪ α)
    (degree : ∀ i j, (A (seed i) j).natDegree ≤ 0)
    (onto : Function.Surjective ((A.map (evalRingHom (0 : K))).submatrix seed id).mulVecLin) :
    Function.Surjective ((A.map (algebraMap K[X] (RatFunc K))).submatrix seed id).mulVecLin := by
  classical
  let B := (A.map (evalRingHom (0 : K))).submatrix seed id
  let σ := algebraMap K (RatFunc K)
  have cmp : (A.map (algebraMap K[X] (RatFunc K))).submatrix seed id = B.map σ := by
    ext i j
    change algebraMap K[X] (RatFunc K) (A (seed i) j) = σ ((A (seed i) j).eval 0)
    rw [eq_C_of_natDegree_le_zero (degree i j),eval_C,C_eq_algebraMap]
    exact (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) _).symm
  have lifted : Function.Surjective B.mulVec := onto
  obtain ⟨D,h⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp lifted
  have h' : B.map σ * D.map σ = 1 := by
    rw [← Matrix.map_mul,h,Matrix.map_one σ (map_zero σ) (map_one σ)]
  rw [cmp]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨D.map σ,h'⟩

private theorem terminal_card {n c : ℕ} (hc : c ≤ n) (nz : c ≠ 0) :
    Fintype.card (PhysicalPrefix n c)+1 = c := by
  let f : PhysicalPrefix n c ≃ Fin (c-1) :=
    { toFun := fun i => ⟨i.val.val-1,by have := i.property; omega⟩
      invFun := fun i => ⟨⟨1+i.val,by omega⟩,by dsimp only; omega⟩
      left_inv := fun i => Subtype.ext (Fin.ext (Nat.add_sub_of_le i.property.1))
      right_inv := fun i => Fin.ext (Nat.add_sub_cancel_left 1 i.val) }
  have h := (Fintype.card_congr f).trans (Fintype.card_fin _)
  omega

/-- Retaining all constant rows of an actual shifted-chain pencil,
its two endpoint charges and exceptional nonzero samples bound the
degree of a whole-kernel primitive polynomial final profile. -/
theorem shiftedChainPencil_scalar_cofactor_cost
    {K ι κ η : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {t g : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (ontoQ : Function.Surjective Q) (ontoG : Function.Surjective G)
    (rank : Fintype.card κ+g=Fintype.card ι) :
    let A := shiftedChainPencil (t := t) Q T D G
    let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
    let τ := algebraMap K[X] (RatFunc K)
    t≤finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker →
    t≤finrank K (affineLeading A R).mulVecLin.ker →
    ∀ (bad : Finset K) (v : (Fin (t+1) × ι) → RatFunc K) (p u : ι → K[X]) (j : ι),
      0∉bad →
      (∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
      p j≠0 →
      (A.map τ).mulVecLin v=0 →
      (∀ w∈(A.map τ).mulVecLin.ker, ∃ a : RatFunc K, w=a • v) →
      (∀ i, v (Fin.last t,i)=τ (p i)/τ (p j)) →
      (∑ i, u i*p i=1) →
      (p j).natDegree+bad.card+(t-1)+(t-1)+Fintype.card η+1 ≤ Fintype.card ι+t*g := by
  classical
  intro A R τ zero leading bad v p u j off high p0 vker line profile bezout
  let seed : (Fin t × κ ⊕ η) ↪ ChainPencilRow t κ η := ⟨Sum.inr,Sum.inr_injective⟩
  have const (i : Fin t × κ ⊕ η) : seed i ∉ R := by
    intro h
    obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
    cases eq
  have deg (i j) : (A i j).natDegree ≤ if i ∈ R then 1 else 0 :=
    shiftedChainPencil_affine Q T D G i j
  have dc (i : Fin t × κ ⊕ η) (j : Fin (t+1) × ι) : (A (seed i) j).natDegree ≤ 0 := by
    simpa only [const i,ite_false] using deg (seed i) j
  have onto := constant_seed_rational_onto A seed dc
    (shiftedChainPencil_constant_onto (t := t) Q T D G 0 ontoQ ontoG)
  have cofactor := rational_rank_one_profile_cofactor_budget A R (insert 0 bad) seed const deg
    onto (fun i => (Fin.last t,i)) j p u v p0 vker line profile bezout
  have finite : bad.card ≤ ∑ a ∈ bad, (finrank K (A.map (evalRingHom a)).mulVecLin.ker-1) := by
    rw [← show (∑ _ ∈ bad, (1:ℕ))=bad.card by simp]
    apply Finset.sum_le_sum
    intro a ha
    have := high a ha
    omega
  let zLoss := finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker-1
  let iLoss := finrank K (affineLeading A R).mulVecLin.ker-1
  let bLoss := ∑ a ∈ bad, (finrank K (A.map (evalRingHom a)).mulVecLin.ker-1)
  have lowerZ : t-1 ≤ zLoss := Nat.sub_le_sub_right zero 1
  have lowerI : t-1 ≤ iLoss := Nat.sub_le_sub_right leading 1
  have known : (p j).natDegree+(zLoss+bLoss)+iLoss+(t*Fintype.card κ+Fintype.card η)+1 ≤
      t*Fintype.card ι+Fintype.card ι := by
    rw [Finset.sum_insert off,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_fin,Nat.add_mul,one_mul] at cofactor
    exact cofactor
  have smaller : (p j).natDegree+((t-1)+bad.card)+(t-1)+(t*Fintype.card κ+Fintype.card η)+1 ≤
      t*Fintype.card ι+Fintype.card ι :=
    (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add lowerZ finite) _) lowerI) _) _).trans known
  have mult : t*Fintype.card κ+t*g=t*Fintype.card ι := by rw [← Nat.mul_add,rank]
  clear * - smaller mult
  omega

/-- The literal final pivot leaves all first-state zero-endpoint
witnesses intact. A coprime scalar factor then adds its full
degree without changing the independent constant rows or the
mixed infinity rank loss of the same selected square solve. -/
theorem shiftedChainPencil_scalar_cofactor_cost_with_final_pivots
    {K ι κ η : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {t g : ℕ}
    (Q T D : (ι → K) →ₗ[K] (κ → K)) (G : (ι → K) →ₗ[K] (η → K))
    (ontoQ : Function.Surjective Q) (ontoG : Function.Surjective G)
    (rank : Fintype.card κ+g=Fintype.card ι) (t₀ : 0<t)
    (zero : t≤finrank K (T.ker ⊓ G.ker : Submodule K (ι → K))) :
    let A := shiftedChainPencil (t := t) Q T D G
    let τ := algebraMap K[X] (RatFunc K)
    t≤finrank K (affineLeading A shiftedChainVariableRows).mulVecLin.ker →
    ∀ (bad : Finset K) (v : (Fin (t+1) × ι) → RatFunc K) (p u : ι → K[X]) (j : ι),
      0∉bad →
      (∀ a∈bad, 2≤finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
      p j≠0 →
      (A.map τ).mulVecLin v=0 →
      (∀ w∈(A.map τ).mulVecLin.ker, ∃ a : RatFunc K, w=a • v) →
      (∀ i, v (Fin.last t,i)=τ (p i)/τ (p j)) →
      (∑ i, u i*p i=1) →
      ∀ E : K[X], IsCoprime E (X-C (0:K)) → (∀ a∈bad, IsCoprime E (X-C a)) →
      (∀ (w : (Fin (t+1) × ι) → K[X]) (s : K[X]),
        (A.map τ).mulVecLin (τ ∘ w)=0 → (∀ i, w (Fin.last t,i)=s*p i) → E∣s) →
      (p j).natDegree+bad.card+t+(t-1)+Fintype.card η+1+E.natDegree ≤ Fintype.card ι+t*g := by
  classical
  intro A τ leading bad v p u j off high p0 vker line profile bezout E apart₀ apart extra
  let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
  let seed : (Fin t × κ ⊕ η) ↪ ChainPencilRow t κ η := ⟨Sum.inr,Sum.inr_injective⟩
  have const (i : Fin t × κ ⊕ η) : seed i ∉ R := by
    intro h
    obtain ⟨_,_,eq⟩ := Finset.mem_map.mp h
    cases eq
  have deg (i j) : (A i j).natDegree ≤ if i ∈ R then 1 else 0 :=
    shiftedChainPencil_affine Q T D G i j
  have dc (i : Fin t × κ ⊕ η) (j : Fin (t+1) × ι) : (A (seed i) j).natDegree ≤ 0 := by
    simpa only [const i,ite_false] using deg (seed i) j
  have onto := constant_seed_rational_onto A seed dc
    (shiftedChainPencil_constant_onto (t := t) Q T D G 0 ontoQ ontoG)
  let e (a : K) : ℕ := if a=0 then t else 1
  let B (j : ι) : Matrix Unit (Fin (t+1) × ι) K := Matrix.of fun _ => Pi.single (Fin.last t,j) 1
  have pivot (j : ι) : (B j).mulVecLin.ker=
      (LinearMap.proj (Fin.last t,j) : (Fin (t+1) × ι → K) →ₗ[K] K).ker := by
    have read (v : Fin (t+1) × ι → K) : (B j).mulVecLin v ()=v (Fin.last t,j) := by
      change (∑ i, (B j) () i*v i)=v (Fin.last t,j)
      simp only [B,Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.last t,j)]
      · rw [Pi.single_eq_same,one_mul]
      · intro i _ ne
        rw [Pi.single_eq_of_ne ne,zero_mul]
      · simp
    apply Submodule.ext
    intro z
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.proj_apply]
    exact ⟨fun zz => (read z).symm.trans (congrFun zz ()),fun zz => funext fun k => by
      cases k; exact (read z).trans zz⟩
  have paid (i : ι) (a : K) (ha : a∈insert 0 bad) :
      e a≤finrank K (pencilRowStack (A.map (evalRingHom a)) (B i)).mulVecLin.ker := by
    by_cases az : a=0
    · subst a
      rw [show e 0=t by simp only [e,ite_true],pencilRowStack_ker,pivot]
      exact zero.trans (shiftedChainPencil_zero_final_pivot_nullity Q T D G t₀ i)
    · have h := pencilRowStack_one_row_kernel_loss (A.map (evalRingHom a)) (B i)
      have hb := high a ((Finset.mem_insert.mp ha).resolve_left az)
      rw [show e a=1 from ite_eq_right az]
      exact (by omega : 1≤finrank K (A.map (evalRingHom a)).mulVecLin.ker-1).trans h
  have budget := rational_rank_one_profile_cofactor_budget_with_final_pivots
    A R (insert 0 bad) seed const deg onto (fun i => (Fin.last t,i)) j p u v
    p0 vker line profile bezout e paid E (fun a ha =>
      (Finset.mem_insert.mp ha).elim (fun h => h.symm ▸ apart₀) (apart a)) extra
  have sum : ∑ a ∈ insert 0 bad, e a=t+bad.card := by
    rw [Finset.sum_insert off,show e 0=t by simp only [e,ite_true],Nat.add_right_inj]
    exact Finset.sum_congr rfl (fun a ha => ite_eq_right (by rintro rfl; exact off ha)) |>.trans (by simp)
  rw [sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_fin,Nat.add_mul,one_mul] at budget
  have mult : t*Fintype.card κ+t*g=t*Fintype.card ι := by rw [← Nat.mul_add,rank]
  have infi : t-1≤finrank K (affineLeading A R).mulVecLin.ker-1 := Nat.sub_le_sub_right leading 1
  clear * - budget mult infi
  omega

/-- The common end-count normalization for the cofactor cost of a
rank-one guarded pencil, in terms of its physical terminal cut. -/
theorem shiftedChainPencil_scalar_cofactor_rank_budget {q b t g h ell c : ℕ} (t₀ : 0<t)
    (ends : t+h=g) (width : ell+1=c)
    (cost : q+b+(t-1)+(t-1)+h+1≤ell+t*g) :
    q+b+2*g+h*(g-1)≤c+g*g := by
  have hg : h*(g-1)+h=h*g := by
    calc
      h*(g-1)+h = h*(g-1)+h*1 := by rw [Nat.mul_one]
      _ = h*((g-1)+1) := (Nat.mul_add _ _ _).symm
      _ = h*g := by rw [Nat.sub_add_cancel (by omega : 1≤g)]
  have mult : t*g+h*g=g*g := by rw [← Nat.add_mul,ends]
  omega

/-- Conditional on a primitive scalar final profile of the entire
guarded kernel, the actual first-deficient cofactor estimates give
degree plus exceptional starts at most m−5. The nonzero finite
samples can be any set of parameters of nullity at least two. -/
theorem ResidualBand.first_deficient_scalar_cofactor_budget
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K) ≠ 0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 3≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (ontoG : Function.Surjective G)
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K)) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let B := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H : Submodule K (I → K) := B.ker ⊓ T.ker
    let t := g-finrank K H
    rowIngress T₀ 0 (e (g-1)+1) (e g) < g →
    IsCompl G.ker H →
    let A := shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ) (L.toLinearMap.comp T)
      (L.toLinearMap.comp B) G
    let τ := algebraMap K[X] (RatFunc K)
    ∀ (bad : Finset K) (v : (Fin (t+1) × I) → RatFunc K) (p u : I → K[X]) (j : I),
      0 ∉ bad →
      (∀ a ∈ bad, 2 ≤ finrank K (A.map (evalRingHom a)).mulVecLin.ker) →
      p j ≠ 0 →
      (A.map τ).mulVecLin v = 0 →
      (∀ w ∈ (A.map τ).mulVecLin.ker, ∃ a : RatFunc K, w = a • v) →
      (∀ i, v (Fin.last t,i) = τ (p i) / τ (p j)) →
      (∑ i, u i*p i = 1) →
      (p j).natDegree + bad.card + 5 ≤ 2*g*g+5*g-1 ∧
        (p j).natDegree + bad.card + 2*g + (finrank K H)*(g-1) ≤ 2*g*g+5*g := by
  classical
  intro T₀ C₀ e c I W B T H t short split A τ bad v p u j off high p0 vker line profile bezout
  let Q := L.toLinearMap.comp W.mkQ
  let D := L.toLinearMap.comp B
  let Y := L.toLinearMap.comp T
  let R := shiftedChainVariableRows (t := t) (κ := κ) (η := η)
  have ontoQ : Function.Surjective Q := L.surjective.comp W.mkQ_surjective
  let h := finrank K H
  have ⟨half,zero,leading⟩ : 2*h ≤ g ∧ t ≤ finrank K (A.map (evalRingHom (0:K))).mulVecLin.ker ∧
      t ≤ finrank K (affineLeading A R).mulVecLin.ker :=
    P.first_deficient_guarded_endpoint_nullities (t := t) anchor origin units top tri
      (by omega : 2 ≤ g) near G L.toLinearMap short split
  have hdim : Fintype.card η = h := by
    have decomp := G.ker.finrank_sup_add_finrank_inf_eq H
    rw [split.sup_eq_top,split.inf_eq_bot,finrank_top,finrank_bot,add_zero] at decomp
    have gdim := G.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ontoG,finrank_top,finrank_fintype_fun_eq_card] at gdim
    change _ = _ + h at decomp
    omega
  have pos : 0 < t := by dsimp only [t]; change 2*h ≤ g at half; omega
  have ends : t+h=g := Nat.sub_add_cancel (by omega)
  let ell := Fintype.card I
  have width : ell+1=c := by
    have atMost : c ≤ d+1 := le_trans (by dsimp only [c]; rw [Nat.mul_assoc]; omega) near
    exact terminal_card atMost (by dsimp only [c]; omega)
  have bOnto : Function.Surjective B :=
    (P.first_deficient_prefix_pencil tri origin top (by omega : 2≤g) near short).1
  have bDim : finrank K B.ker=g :=
    (P.first_deficient_prefix_kernel tri origin top (by omega : 2≤g) near short).2
  have rankB := B.finrank_range_add_finrank_ker
  have chart := L.finrank_eq.trans (finrank_fintype_fun_eq_card _)
  rw [LinearMap.range_eq_top.mpr bOnto,finrank_top,chart,bDim,finrank_fintype_fun_eq_card] at rankB
  have cost := shiftedChainPencil_scalar_cofactor_cost (t := t) Q Y D G ontoQ ontoG rankB
    zero leading bad v p u j off high p0 vker line profile bezout
  rw [hdim] at cost
  change (p j).natDegree+bad.card+(t-1)+(t-1)+h+1≤ell+t*g at cost
  refine ⟨first_deficient_scalar_cofactor_arithmetic large ends pos width cost,?_⟩
  change ell+1=g*g+5*g at width
  have main := shiftedChainPencil_scalar_cofactor_rank_budget pos ends width cost
  exact main.trans_eq (by rw [Nat.mul_assoc]; omega)

end RKResearch.Certified.Graded.Chronological
