module

public import RKCert.ReviewedNative.PolynomialTrackingStep
public import RKCert.ReviewedNative.StageRestriction

@[expose] public section

namespace RKResearch.Certified.PolynomialTracking
open RKResearch FiniteRootedTree Polynomial RKResearch.FiniteSeries
open RKResearch.Certified.Graded RKResearch.Certified.HeightUnroll
open RKResearch.Certified.CausalStageMerge RKResearch.Certified.AlgebraSampling
open scoped Matrix FiniteRootedTree BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

/-- Equality on monomials is equality on the entire bounded polynomial
space, regardless of which original nodes are assigned zero weight. -/
def SameMoments (c : Fin (m+1) → K) (b w : Fin (m+1) → K) (M : ℕ) : Prop :=
  ∀ d ≤ M, ∑ j, b j*c j^d = ∑ j, w j*c j^d

omit [CharZero K] in
theorem sameMoments_eval (c : Fin (m+1) → K) (b w : Fin (m+1) → K)
    (M : ℕ) (h : SameMoments c b w M) (P : K[X]) (hP : P.natDegree≤M) :
    ∑ j, b j*P.eval (c j) = ∑ j, w j*P.eval (c j) := by
  have hex := P.as_sum_range' (n:=M+1) (by omega)
  have he (x : K) : P.eval x = ∑ d ∈ Finset.range (M+1), P.coeff d*x^d := by
    conv_lhs => rw [hex]
    simp [eval_finsetSum,eval_monomial,mul_comm]
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_left_comm _ (P.coeff d), ← Finset.mul_sum]
  rw [h d (by have := Finset.mem_range.mp hd; omega)]

theorem sameMoments_tree (p M : ℕ) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (hm : p≤m+1) (hM : p≤M+1)
    (b w : Fin (m+1)→K) (h : SameMoments c b w M)
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤p) :
    b ⬝ᵥ Φ t (primitiveMatrix p c) = w ⬝ᵥ Φ t (primitiveMatrix p c) := by
  have ht0 := t.order.pos
  have hnorm := primitiveMatrix_normTree p c hc hm t ht
  have hnz : ((t.forestFactorial:ℕ):K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.forestFactorial.pos)
  apply mul_left_cancel₀ hnz
  have he (v : Fin (m+1)→K) :
      ((t.forestFactorial:ℕ):K)*(v ⬝ᵥ Φ t (primitiveMatrix p c)) =
      v ⬝ᵥ normTree (primitiveMatrix p c) t := by
    simp only [normTree,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he,he,hnorm]
  exact h _ (by omega)

theorem replace_output_order (p M : ℕ) (hp : 1≤p) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (hm : p≤m+1) (hM : p≤M+1)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) M) :
    HasOrder p (unroll (primitiveMatrix p c) (p-1)) (unrollOutput b (p-1)) := by
  intro t ht
  rw [unroll_elementary,ite_eq_left (show treeHeight t≤p-1 by have := treeHeight_lt_order t; omega)]
  rw [sameMoments_tree p M c hc hm hM b _ hb t ht]
  exact primitiveMatrix_order p c hc hm t ht

theorem replace_output_not_next (p : ℕ) (hp : 1≤p) (c : Fin (m+1)→K)
    (b : Fin (m+1)→K) :
    ¬ HasOrder (p+1) (unroll (primitiveMatrix p c) (p-1)) (unrollOutput b (p-1)) := by
  intro h
  have hf := h (tallTree p.succPNat) (by simp)
  rw [unroll_elementary,ite_eq_right (by rw [treeHeight_tallTree]; simp; omega),mul_zero] at hf
  exact zero_ne_one hf

theorem replace_output_endpoint (p r : ℕ) (hp : 2≤p) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (hm : p+r≤m)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) (p+r))
    (F D : K[X]) (hF : F.natDegree≤p) (hD : D.natDegree≤r) :
    F.coeff 0 + ∑ j, b j * trackingRhs F D (c j)
        (sampledIterate p c F D (p-2) j) = F.eval 1 := by
  have he := sampledIterate_exact p r (by omega) c hc (by simp;omega) F D hF hD (p-2)
  have hR (j : Fin (m+1)) : trackingRhs F D (c j)
        (sampledIterate p c F D (p-2) j) =
      (F.derivative+D*(iterate p F D (p-2)-F)).eval (c j) := by
    rw [he]
    simp [trackingRhs]
  have h := sameMoments_eval c b (primitiveOutput p c) (p+r) hb _
    (sampled_rhs_degree p r (by omega) F D hF hD (p-2))
  simp only [←hR] at h
  rw [h]
  have he' := sampled_endpoint_exact p r hp c hc (by simp;omega) F D hF hD
  rw [sampledPrimitive_eval] at he'
  exact he'

omit [CharZero K] in
/-- All scalar stage equations pass to an input-closed principal restriction.
This is not specific to polynomial tracking. -/
theorem restrict_stage_equations {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I K) (e : J ↪ I)
    (closed : ∀ i : J, ∀ j ∉ Set.range e, A (e i) j=0)
    (f : K→K→K) (y : K) (Y : I→K)
    (hY : ∀ i, Y i=y+(A*ᵥ(fun j=>f ((A*ᵥ1) j) (Y j))) i) :
    ∀ i, (Y∘e) i=y+(A.submatrix e e*ᵥ(fun j=>f ((A.submatrix e e*ᵥ1) j) ((Y∘e) j))) i := by
  have hc : A.submatrix e e*ᵥ1=(A*ᵥ1)∘e :=
    StageRestriction.mulVec_principal e closed (1 : I→K)
  intro i
  rw [hc]
  rw [show (fun j=>f (((A*ᵥ1)∘e) j) ((Y∘e) j))=(fun j=>f ((A*ᵥ1) j) (Y j))∘e from rfl]
  rw [StageRestriction.mulVec_principal e closed]
  exact hY (e i)

omit [CharZero K] in
theorem restrict_step_output {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I K) (b : I→K) (e : J ↪ I)
    (closed : ∀ i : J, ∀ j ∉ Set.range e, A (e i) j=0)
    (zero : ∀ j ∉ Set.range e, b j=0) (f : K→K→K) (Y : I→K) :
    (b∘e) ⬝ᵥ (fun j=>f ((A.submatrix e e*ᵥ1) j) ((Y∘e) j)) =
      b ⬝ᵥ (fun j=>f ((A*ᵥ1) j) (Y j)) := by
  have hc : A.submatrix e e*ᵥ1=(A*ᵥ1)∘e :=
    StageRestriction.mulVec_principal e closed (1 : I→K)
  rw [hc]
  exact Fintype.sum_of_injective e e.injective _ _
    (fun i hi=>by rw [zero i hi,zero_mul]) (fun _=>rfl)

omit [CharZero K] in
/-- Arbitrary terminal weights on the original unrolled grid. The
rows and stage values are independent of the output functional. -/
theorem layer_output_weights (p : ℕ) (hp : 2≤p) (c : Fin (m+1)→K)
    (b : Fin (m+1)→K) (F D : K[X]) :
    unrollOutput b (p-1) ⬝ᵥ
      (fun j=>trackingRhs F D (layerClock c j) (layerValue p c F D j)) =
      ∑ j, b j * trackingRhs F D (c j) (sampledIterate p c F D (p-2) j) := by
  let l : Fin ((p-1)+1) := ⟨p-1,by omega⟩
  rw [dotProduct,Fintype.sum_sigma,Finset.sum_eq_single l]
  · have hl : l.val≠0 := by dsimp [l];omega
    have hs : l.val-1=p-2 := by dsimp [l];omega
    simp [unrollOutput,l,layerClock,layerValue,hl,hs]
  · intro j _ hj
    have hn : j.val≠p-1 := fun h=>hj (Fin.ext h)
    simp [unrollOutput,hn]
  · simp

/-- The original stage folding preserves the actual tracking solution
for any terminal quadrature having the same required moments. -/
theorem folded_output_tracking (p r : ℕ) (hp : 2≤p) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (h0 : c 0=0) (hm : p+r≤m)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) (p+r))
    (F D : K[X]) (hF : F.natDegree≤p) (hD : D.natDegree≤r) :
    let A := foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1))
    let w := foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1))
    ∃ Y : TrackingStage (p-1) m→K,
      (∀ i, Y i=F.coeff 0+(A*ᵥ(fun j=>trackingRhs F D ((A*ᵥ1) j) (Y j))) i) ∧
      F.coeff 0+w ⬝ᵥ (fun j=>trackingRhs F D ((A*ᵥ1) j) (Y j))=F.eval 1 := by
  dsimp only
  let A := unroll (primitiveMatrix p c) (p-1)
  let B := foldedMatrix (@redirect (p-1) m) keep A
  let Y := layerValue (L:=p-1) p c F D
  let Z := Y∘keep
  let v := fun j=>trackingRhs F D ((B*ᵥ1) j) (Z j)
  let u := fun j=>trackingRhs F D ((A*ᵥ1) j) (Y j)
  have hr := unroll_respects_redirect (L:=p-1) p c h0
  have hc' : A*ᵥ1=(B*ᵥ1)∘redirect := mulVec_pullback hr (1 : TrackingStage (p-1) m→K)
  have hY : Z∘redirect=Y := funext fun i=>(layer_pullback p c h0 F D i).2
  have hv : v∘redirect=u := by
    funext i
    change trackingRhs F D ((B*ᵥ1) (redirect i)) (Z (redirect i))=
      trackingRhs F D ((A*ᵥ1) i) (Y i)
    rw [congrFun hc' i,←congrFun hY i]
    rfl
  have ha : A*ᵥu=(B*ᵥv)∘redirect := by rw [←hv]; exact mulVec_pullback hr v
  refine ⟨Z,?_,?_⟩
  · intro i
    have hs := layerValue_stage_equation (L:=p-1) p (by omega) c hc F D (keep i)
    change Z i=F.coeff 0+(A*ᵥu) (keep i) at hs
    rw [ha,Function.comp_apply,redirect_keep] at hs
    exact hs
  · change F.coeff 0+foldedWeights redirect (unrollOutput b (p-1)) ⬝ᵥ v=F.eval 1
    rw [dot_foldedWeights,hv]
    change F.coeff 0+unrollOutput b (p-1) ⬝ᵥ u=F.eval 1
    dsimp only [A,u,Y]
    rw [←layerClock_eq_nodes p (by omega) c hc,layer_output_weights p hp c b]
    exact replace_output_endpoint p r hp c hc hm b hb F D hF hD

/-- Compress to any chronological, input-closed subsequence containing
the output support. The only conditions on the terminal quadrature
are the bounded moments, not the original grid's cardinal weights. -/
theorem compressed_tracking_tableau (p r : ℕ) (hp : 2≤p) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (h0 : c 0=0) (hm : p+r≤m)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) (p+r))
    {s : ℕ} (e : Fin s ↪ TrackingStage (p-1) m)
    (hmono : ∀ i j : Fin s, i≤j → (e i).1≤(e j).1)
    (he : ∀ j : TrackingStage (p-1) m, j.1.val<p-1 → j∈Set.range e)
    (hz : ∀ j ∉ Set.range e,
      foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1)) j=0) :
    let A := (foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1))).submatrix e e
    let w := foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1))∘e
    (∀ i j,i≤j→A i j=0) ∧ HasOrder p A w ∧ ¬ HasOrder (p+1) A w ∧
      TracksPolynomials p r A w := by
  dsimp only
  let B := foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1))
  let w := foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1))
  let A := B.submatrix e e
  have hA : ∀ i j, i≤j → A i j=0 := fun i j hij=>folded_primitive_strict p c _ _ (hmono i j hij)
  have hclosed (i : Fin s) (j : TrackingStage (p-1) m) (hj : j∉Set.range e) : B (e i) j=0 := by
    apply folded_primitive_strict
    have hn : ¬ j.1.val<p-1 := fun h=>hj (he j h)
    change (e i).1.val≤j.1.val
    have := (e i).1.isLt
    omega
  have hord (q : ℕ) : HasOrder q A (w∘e) ↔ HasOrder q B w := by
    simp only [HasOrder,A,StageRestriction.scalar_principal e hclosed w hz]
  have hf (q : ℕ) : HasOrder q (unroll (primitiveMatrix p c) (p-1)) (unrollOutput b (p-1))
      ↔ HasOrder q B w := hasOrder_iff_folded (unroll_respects_redirect p c h0) _ q
  refine ⟨hA,(hord p).2 ((hf p).1 (replace_output_order p (p+r) (by omega) c hc (by omega) (by omega) b hb)),
    fun h=>replace_output_not_next p (by omega) c b ((hf (p+1)).2 ((hord (p+1)).1 h)),?_⟩
  intro F D hF hD
  obtain ⟨Y,hY,hout⟩ := folded_output_tracking p r hp c hc h0 hm b hb F D hF hD
  have hZ := restrict_stage_equations B e hclosed (trackingRhs F D) (F.coeff 0) Y hY
  refine ⟨Y∘e,hZ,?_,fun Z h=>explicit_stage_unique A hA (trackingRhs F D) _ Z (Y∘e) h hZ⟩
  rw [restrict_step_output B w e hclosed hz (trackingRhs F D) Y]
  exact hout

end
end RKResearch.Certified.PolynomialTracking
