module

public import RKCert.ReviewedNative.Chronological.AnchoredChainSamples
public import RKCert.ReviewedNative.Chronological.ScalarPencilProfileSample
import Lean.Elab.Tactic.Omega

public section

/-! # Align one genuine guarded sample to the exact scalar model -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix Module Polynomial Reverse

set_option maxHeartbeats 1700000

private theorem composed_guarded_sample_mem
    {K I κ η : Type*} [Field K] [Fintype I] [DecidableEq I] {t : ℕ}
    (W : Submodule K (I → K)) (D T : (I → K) →ₗ[K] ((I → K) ⧸ W))
    (G : (I → K) →ₗ[K] (η → K)) (L : ((I → K) ⧸ W) ≃ₗ[K] (κ → K))
    (a : K) (v : Fin (t+1) → I → K)
    (primitive : ∀ i : Fin (t+1), T (v i)=(a+(i.val:K)) • D (v i))
    (shift : chainShiftRows W.mkQ T t v=0) (guard : G (v 0)=0) :
    (fun j : Fin (t+1) × I => v j.1 j.2)∈
      ((shiftedChainPencil (t := t) (L.toLinearMap.comp W.mkQ) (L.toLinearMap.comp T)
        (L.toLinearMap.comp D) G).map (evalRingHom a)).mulVecLin.ker := by
  apply (shiftedChainPencil_sample_iff _ _ _ G a v).mpr
  refine ⟨?_,?_,guard⟩
  · intro i
    change L (T (v i))=(a+(i.val:K)) • L (D (v i))
    rw [primitive,map_smul]
  · funext i j
    have eq := congrFun shift i
    change W.mkQ (v i.succ)-T (v i.castSucc)=0 at eq
    change (L (W.mkQ (v i.succ))-L (T (v i.castSucc))) j=0
    rw [sub_eq_zero.mp eq,sub_self,Pi.zero_apply]

/-- Align one simple paid guarded chain with the genuine RK
columns on its unprojected states and on the visible guarded head. -/
theorem ResidualBand.anchored_scalar_sample_alignment
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    {h c : ℕ} (hc : h≤c)
    (visible : ∀ w∈P.W, (∀ k : Fin (d+1), k.val<h → w k=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
    {s t : ℕ} (s₀ : 0<s) (t₂ : 2≤t) (st : s+t≤d) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    IsCompl G.ker H → (∀ v∈H, ∀ i : I, i.val.val<h → v i=0) →
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let ρ := algebraMap K[X] (RatFunc K)
    let a := ((s+1:ℕ):K)
    let E := (A.map (evalRingHom a)).mulVecLin.ker
    ∀ (p : I → K[X]) (q : ℕ) (μ : K), μ≠0 →
      (∃ r : I → K[X], ∑ k, r k*p k=1) →
      let u := ρ ∘ p
      u∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' u=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) u) →
      finrank K E=1 →
      (∀ i : Fin t, a+(i.val:K)≠0 ∧ a+(i.val:K)+(q:K)≠0) →
      let raw (i : Fin (t+1)) : I → K := fun k => P.powerColumn ⟨s+i.val,by have := i.isLt; omega⟩ k.val
      ∃ w : Fin (t+1) → K, (∀ i, w i≠0) ∧
        (∀ i, i≠0 → raw i=w i • (fun k => (p k).eval (a+(i.val:K)))) ∧
        (∀ k : I, k.val.val < h → raw 0 k=w 0*(p k).eval a) ∧
        ∀ i : Fin t, w i.succ=(μ*(a+(i.val:K))/(a+(i.val:K)+(q:K)))*w i.castSucc := by
  classical
  intro I W D T H split support Q' D' T' A ρ a E p q μ μ₀ bezout u pen scalar rank paid raw
  obtain ⟨actual,actualNZ,primitive,shift,guard,genuine,⟨z,zH,initial⟩⟩ :=
    P.actual_chain_sample_with_later_reads anchor origin units top tri hc visible G s₀ t₂ st split.sup_eq_top support
  obtain ⟨model,w,zModel,vH,modelNZ,modelE,w0,model0,wNZ,later,ratio⟩ :=
    scalar_polynomial_guarded_sample Q' T' D' G p μ (q:K) a μ₀ (by omega : 0<t) paid
      bezout pen scalar (by
        change G.ker ⊔ (D'.ker ⊓ T'.ker)=⊤
        have Lker : L.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr L.injective
        change G.ker ⊔ ((L.toLinearMap.comp D).ker ⊓ (L.toLinearMap.comp T).ker)=⊤
        rw [LinearMap.ker_comp_of_ker_eq_bot D Lker,LinearMap.ker_comp_of_ker_eq_bot T Lker]
        exact split.sup_eq_top)
  have vOwn : zModel∈H := by
    change zModel∈(L.toLinearMap.comp D).ker ⊓ (L.toLinearMap.comp T).ker at vH
    have Lker : L.toLinearMap.ker=⊥ := LinearMap.ker_eq_bot.mpr L.injective
    rwa [LinearMap.ker_comp_of_ker_eq_bot D Lker,LinearMap.ker_comp_of_ker_eq_bot T Lker] at vH
  let ac : (Fin (t+1) × I) → K := fun j => actual j.1 j.2
  let mo : (Fin (t+1) × I) → K := fun j => model j.1 j.2
  have ac0 : ac≠0 := fun zero => actualNZ (funext fun i => funext fun k => congrFun zero (i,k))
  have mo0 : mo≠0 := fun zero => modelNZ (funext fun i => funext fun k => congrFun zero (i,k))
  have acE : ac∈E := composed_guarded_sample_mem W D T G L a actual primitive shift guard
  have moE : mo∈E := modelE
  have contain : Submodule.span K {mo}≤E := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr moE)
  have eq : Submodule.span K {mo}=E := by
    apply Submodule.eq_of_le_of_finrank_le contain
    rw [finrank_span_singleton mo0,rank]
  obtain ⟨α,scaled⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ acE)
  have α₀ : α≠0 := by
    intro z
    rw [z,zero_smul] at scaled
    exact ac0 scaled.symm
  have together (i : Fin (t+1)) : α • model i=actual i := funext fun k => congrFun scaled (i,k)
  let v (i : Fin (t+1)) := α*w i
  refine ⟨v,fun i => mul_ne_zero α₀ (wNZ i),?_,?_,?_⟩
  · intro i hi
    have orig : actual i=raw i := genuine i hi
    rw [← orig,← together,later i hi,smul_smul]
  · intro k kh
    have acEq := congrFun initial k
    have moEq := congrFun model0 k
    change actual 0 k+z k=raw 0 k at acEq
    change model 0 k+zModel k=(p k).eval a at moEq
    rw [support z zH k kh,add_zero] at acEq
    rw [support zModel vOwn k kh,add_zero] at moEq
    calc
      _ = actual 0 k := acEq.symm
      _ = α*model 0 k := (congrFun (together 0) k).symm
      _ = _ := by
        change α*model 0 k=(α*w 0)*(p k).eval a
        rw [w0,mul_one,moEq]
  · intro i
    change α*w i.succ=(μ*(a+(i.val:K))/(a+(i.val:K)+(q:K)))*(α*w i.castSucc)
    rw [ratio]
    ring


/-- At a simple paid start, a genuine first-deficient sample has
one nonzero common scaling of the polynomial model. The ratios
are exact on consecutive genuine states after the guarded head;
the initial state agrees through the detecting normalizing head.
The paid denominator hypothesis is explicit. -/
theorem ResidualBand.first_deficient_scalar_sample_alignment
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ k : ℕ, 0<k → k≤d → (k:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K))
    {s t : ℕ} (s₀ : 0<s) (t₂ : 2≤t) (st : s+t≤d) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → IsCompl G.ker H →
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let ρ := algebraMap K[X] (RatFunc K)
    let a := ((s+1:ℕ):K)
    let E := (A.map (evalRingHom a)).mulVecLin.ker
    ∀ (p : I → K[X]) (q : ℕ) (μ : K), μ≠0 →
      (∃ r : I → K[X], ∑ k, r k*p k=1) →
      let u := ρ ∘ p
      u∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' u=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) u) →
      finrank K E=1 →
      (∀ i : Fin t, a+(i.val:K)≠0 ∧ a+(i.val:K)+(q:K)≠0) →
      let raw (i : Fin (t+1)) : I → K := fun k => P.powerColumn ⟨s+i.val,by have := i.isLt; omega⟩ k.val
      let h := g*g+3*g
      ∃ w : Fin (t+1) → K, (∀ i, w i≠0) ∧
        (∀ i, i≠0 → raw i=w i • (fun k => (p k).eval (a+(i.val:K)))) ∧
        (∀ k : I, k.val.val < h → raw 0 k=w 0*(p k).eval a) ∧
        ∀ i : Fin t, w i.succ=(μ*(a+(i.val:K))/(a+(i.val:K)+(q:K)))*w i.castSucc := by
  intro T₀ C₀ e c I W D T H short split
  have hc : g*g+3*g≤c := by dsimp only [c]; omega
  obtain ⟨visible,support⟩ := P.first_deficient_sample_geometry origin top tri large near short
  exact P.anchored_scalar_sample_alignment anchor origin units top tri hc visible G L s₀ t₂ st split support

/-- A paid denominator collision after the first two transitions
already consumes the sampled nullity budget. Only actual head
visibility and invisibility of the dead guard directions are used. -/
theorem ResidualBand.anchored_scalar_late_collision_bad
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    {h c : ℕ} (hc : h≤c)
    (visible : ∀ w∈P.W, (∀ k : Fin (d+1), k.val<h → w k=0) → w=0)
    (G : (PhysicalPrefix (d+1) c → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) c → K) ⧸ prefixErrors P.W c) ≃ₗ[K] (κ → K))
    {s t : ℕ} (s₀ : 0<s) (t₂ : 2≤t) (st : s+t≤d) :
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    IsCompl G.ker H → (∀ v∈H, ∀ i : I, i.val.val<h → v i=0) →
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let ρ := algebraMap K[X] (RatFunc K)
    let a := ((s+1:ℕ):K)
    let E := (A.map (evalRingHom a)).mulVecLin.ker
    ∀ (p : I → K[X]) (q : ℕ) (μ : K), μ≠0 →
      (∃ r : I → K[X], ∑ j, r j*p j=1) →
      let u := ρ ∘ p
      u∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' u=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) u) →
      (∀ i : Fin t, a+(i.val:K)≠0) →
      ∀ k : Fin t, 2≤k.val → a+(k.val:K)+(q:K)=0 → 2≤finrank K E := by
  classical
  intro I W D T H split support Q' D' T' A ρ a E p q μ μ₀ bezout u pen scalar paid k late collision
  obtain ⟨actual,_,primitive,shift,guard,genuine,⟨z,zH,initial⟩⟩ :=
    P.actual_chain_sample_with_later_reads anchor origin units top tri hc visible G s₀ t₂ st split.sup_eq_top support
  obtain ⟨model,modelNZ,modelE,early⟩ :=
    scalar_polynomial_collision_sample Q' T' D' G p μ (q:K) a μ₀ paid k collision bezout pen scalar
  let ac : (Fin (t+1) × I) → K := fun j => actual j.1 j.2
  let mo : (Fin (t+1) × I) → K := fun j => model j.1 j.2
  have mo0 : mo≠0 := fun zero => modelNZ (funext fun i => funext fun j => congrFun zero (i,j))
  have acE : ac∈E := composed_guarded_sample_mem W D T G L a actual primitive shift guard
  have moE : mo∈E := modelE
  have contain : Submodule.span K {mo}≤E := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr moE)
  have low := Submodule.finrank_mono contain
  rw [finrank_span_singleton mo0] at low
  by_contra small
  have high : finrank K E<2 := lt_of_not_ge small
  have rank : finrank K E=1 := Nat.le_antisymm (Nat.le_of_lt_succ high) low
  have eq : Submodule.span K {mo}=E := by
    apply Submodule.eq_of_le_of_finrank_le contain
    rw [finrank_span_singleton mo0,rank]
  obtain ⟨α,scaled⟩ := Submodule.mem_span_singleton.mp (eq.symm ▸ acE)
  have together (i : Fin (t+1)) : α • model i=actual i := funext fun j => congrFun scaled (i,j)
  let raw (i : Fin (t+1)) : I → K := fun j => P.powerColumn ⟨s+i.val,by have := i.isLt; omega⟩ j.val
  apply P.power_no_three_physical_prefix anchor origin units top tri hc visible s₀ (by omega)
  intro j u' read
  let i : Fin (t+1) := ⟨j.val,by have := j.isLt; omega⟩
  have zero : actual i=0 := by
    rw [← together i,early i (by have := j.isLt; dsimp only [i]; omega),smul_zero]
  change raw i u'=0
  by_cases hi : i=0
  · rw [hi]
    have z0 : actual 0=0 := by simpa only [hi] using zero
    have ini := congrFun initial u'
    change actual 0 u'+z u'=raw 0 u' at ini
    rw [z0,support z zH u' read,Pi.zero_apply,zero_add] at ini
    exact ini.symm
  · simpa only [genuine i hi,Pi.zero_apply] using congrFun zero u'

/-- A collision after the first two edges already belongs to the bad
start budget: a backward model has three zero states, whereas the
literal guarded RK sample cannot have those same three states zero. -/
theorem ResidualBand.first_deficient_late_collision_bad
    {K κ η : Type*} [Field K] [Fintype κ] [Fintype η] [DecidableEq κ] [DecidableEq η] {d g : ℕ}
    (P : ResidualBand K d g) (anchor : P.x 0=0)
    (origin : ∀ w∈P.W, w 0=0) (units : ∀ n : ℕ, 0<n → n≤d → (n:K)≠0)
    (top : P.TopPaid) (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (large : 2≤g) (near : 2*g*g+5*g≤d+1)
    (G : (PhysicalPrefix (d+1) (g*g+5*g) → K) →ₗ[K] (η → K))
    (L : ((PhysicalPrefix (d+1) (g*g+5*g) → K) ⧸ prefixErrors P.W (g*g+5*g)) ≃ₗ[K] (κ → K))
    {s t : ℕ} (s₀ : 0<s) (t₂ : 2≤t) (st : s+t≤d) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let e := rowEnd T₀ (C₀ ⊓ annih P.W)
    let c := g*g+5*g
    let I := PhysicalPrefix (d+1) c
    let W := prefixErrors P.W c
    let D := prefixPrimitive P.primitiveMatrix P.W c
    let T := prefixClock P.x P.W c
    let H := D.ker ⊓ T.ker
    rowIngress T₀ 0 (e (g-1)+1) (e g)<g → IsCompl G.ker H →
    let Q' := L.toLinearMap.comp W.mkQ
    let D' := L.toLinearMap.comp D
    let T' := L.toLinearMap.comp T
    let A := shiftedChainPencil (t := t) Q' T' D' G
    let ρ := algebraMap K[X] (RatFunc K)
    let a := ((s+1:ℕ):K)
    let E := (A.map (evalRingHom a)).mulVecLin.ker
    ∀ (p : I → K[X]) (q : ℕ) (μ : K), μ≠0 →
      (∃ r : I → K[X], ∑ j, r j*p j=1) →
      let u := ρ ∘ p
      u∈rationalPencilKernel T'.toMatrix' D'.toMatrix' 0 →
      ρ (X+C (q:K)) • rationalRead D'.toMatrix' u=
        RatFunc.C μ • rationalRead Q'.toMatrix' (parameterShiftVec I (1:K) u) →
      (∀ i : Fin t, a+(i.val:K)≠0) →
      ∀ k : Fin t, 2≤k.val → a+(k.val:K)+(q:K)=0 → 2≤finrank K E := by
  intro T₀ C₀ e c I W D T H short split
  have hc : g*g+3*g≤c := by dsimp only [c]; omega
  obtain ⟨visible,support⟩ := P.first_deficient_sample_geometry origin top tri large near short
  exact P.anchored_scalar_late_collision_bad anchor origin units top tri hc visible G L s₀ t₂ st split support


end RKResearch.Certified.Graded.Chronological
