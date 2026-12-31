module

public import RKCert.ReviewedNative.PolynomialTrackingOrder

@[expose] public section

namespace RKResearch.Certified.PolynomialTracking
open RKResearch FiniteRootedTree Polynomial
open RKResearch.Certified.Graded RKResearch.Certified.HeightUnroll
open RKResearch.Certified.CausalStageMerge RKResearch.Certified.AlgebraSampling
open scoped Matrix FiniteRootedTree BigOperators
noncomputable section
variable {K : Type*} [Field K] {L m : ℕ}

/-- The scalar right-hand side in normalized step time. -/
def trackingRhs (F D : K[X]) (x y : K) : K :=
  F.derivative.eval x + D.eval x * (y - F.eval x)

def layerClock (c : Fin (m+1) → K) (i : Σ _ : Fin (L+1), Fin (m+1)) : K :=
  if i.1.val=0 then 0 else c i.2

def layerValue (p : ℕ) (c : Fin (m+1) → K) (F D : K[X])
    (i : Σ _ : Fin (L+1), Fin (m+1)) : K :=
  if i.1.val=0 then F.coeff 0 else sampledIterate p c F D (i.1.val-1) i.2

theorem sampledIterate_zero (p : ℕ) (c : Fin (m+1) → K) (h0 : c 0=0)
    (F D : K[X]) (n : ℕ) : sampledIterate p c F D n 0=F.coeff 0 := by
  cases n with
  | zero => simp [sampledIterate,h0]
  | succ n =>
    simp only [sampledIterate,h0]
    rw [sampledPrimitive_eval]
    simp [primitiveRow_zero]

theorem trackingRhs_origin (F D : K[X]) : trackingRhs F D 0 (F.coeff 0)=F.coeff 1 := by
  rw [trackingRhs,←coeff_zero_eq_eval_zero F.derivative,←coeff_zero_eq_eval_zero F,
    coeff_derivative]
  simp

theorem layerClock_eq_nodes (p : ℕ) (hp : 1≤p) (c : Fin (m+1) → K)
    (hc : Function.Injective c) :
    layerClock (L:=L) c = unroll (primitiveMatrix p c) L *ᵥ 1 := by
  funext i
  rcases i with ⟨l,k⟩
  by_cases hl : l.val=0
  · rw [unroll_action_zero _ _ _ hl]
    simp [layerClock,hl]
  · let j : Fin (L+1) := ⟨l.val-1,by have :=l.isLt;omega⟩
    have hj : l.val=j.val+1 := by change l.val=l.val-1+1;omega
    rw [unroll_action _ _ l j hj]
    simp only [layerClock,hl,ite_false,Matrix.mulVec,dotProduct,Pi.one_apply,mul_one]
    exact (primitiveRow_sum p hp c hc (by simp) (c k)).symm

/-- The literal unrolled stage equations, not merely a formal iteration:
every state is the initial value plus its actual tableau row applied to
the right-hand-side samples at the actual tableau clocks. -/
theorem layerValue_stage_equation (p : ℕ) (hp : 1≤p) (c : Fin (m+1) → K)
    (hc : Function.Injective c) (F D : K[X]) :
    let A := unroll (primitiveMatrix p c) L
    let Y := layerValue (L:=L) p c F D
    ∀ i, Y i = F.coeff 0 + (A *ᵥ (fun j => trackingRhs F D ((A*ᵥ1) j) (Y j))) i := by
  dsimp only
  rw [←layerClock_eq_nodes p hp c hc]
  rintro ⟨l,k⟩
  by_cases hl : l.val=0
  · rw [unroll_action_zero _ _ _ hl]
    simp [layerValue,hl]
  · let j : Fin (L+1) := ⟨l.val-1,by have :=l.isLt;omega⟩
    have hj : l.val=j.val+1 := by change l.val=l.val-1+1;omega
    rw [unroll_action _ _ l j hj]
    by_cases hj0 : j.val=0
    · have h1 : l.val-1=0 := by omega
      simp only [layerValue,layerClock,hl,hj0,ite_true,ite_false,h1,sampledIterate,
        trackingRhs_origin,Matrix.mulVec,dotProduct,primitiveMatrix]
      rw [←Finset.sum_mul,primitiveRow_sum p hp c hc (by simp)]
      ring
    · have h1 : l.val-1=(j.val-1)+1 := by omega
      simp only [layerValue,layerClock,hl,hj0,ite_false,h1,sampledIterate]
      rw [sampledPrimitive_eval]
      simp only [Matrix.mulVec,dotProduct,primitiveMatrix,trackingRhs]

theorem layer_output (p : ℕ) (hp : 2≤p) (c : Fin (m+1) → K)
    (F D : K[X]) :
    F.coeff 0 + unrollOutput (primitiveOutput p c) (p-1) ⬝ᵥ
      (fun j => trackingRhs F D (layerClock c j) (layerValue p c F D j)) =
    F.coeff 0 + (sampledPrimitive p c (fun j => trackingRhs F D (c j)
      (sampledIterate p c F D (p-2) j))).eval 1 := by
  let l : Fin ((p-1)+1) := ⟨p-1, by omega⟩
  rw [dotProduct,Fintype.sum_sigma,Finset.sum_eq_single l]
  · rw [sampledPrimitive_eval]
    have hl : l.val≠0 := by dsimp [l]; omega
    have hsub : l.val-1=p-2 := by dsimp [l]; omega
    simp [unrollOutput,l,layerClock,layerValue,hl,hsub,primitiveOutput]
  · intro j _ hj
    have hn : j.val≠p-1 := fun h => hj (Fin.ext h)
    simp [unrollOutput,hn]
  · simp

/-- The retained representative has exactly the original clock and state. -/
theorem layer_pullback (p : ℕ) (c : Fin (m+1) → K) (h0 : c 0=0)
    (F D : K[X]) (i : Σ _ : Fin (L+1), Fin (m+1)) :
    layerClock c (keep (redirect i))=layerClock c i ∧
    layerValue p c F D (keep (redirect i))=layerValue p c F D i := by
  rcases i with ⟨l,k⟩
  by_cases hi : l.val=0 ∨ k.val=0
  · rw [redirect,dite_eq_left hi]
    rcases hi with hl|hk
    · simp [keep,origin,layerClock,layerValue,hl]
    · have he : k=0 := Fin.ext hk
      subst k
      by_cases hl : l.val=0
      · simp [keep,origin,layerClock,layerValue,hl]
      · simp [keep,origin,layerClock,layerValue,hl,h0,sampledIterate_zero p c h0]
  · have h1 : l.val≠0 := fun e=>hi (Or.inl e)
    have h2 : k.val≠0 := fun e=>hi (Or.inr e)
    have he : keep (redirect (⟨l,k⟩ : Σ _ : Fin (L+1), Fin (m+1)))=⟨l,k⟩ := by
      rw [redirect,dite_eq_right hi]
      simp only [keep,h1]
      congr 1
      exact Fin.ext (by simp; omega)
    rw [he]
    trivial

theorem redirect_keep {L m : ℕ} (i : TrackingStage L m) :
    redirect (keep i)=i := by
  rcases i with ⟨l,k⟩
  by_cases hl : l.val=0
  · have he : l=0 := Fin.ext hl
    subst l
    have hk : k.val=0 := by have hh:=k.isLt; simp at hh; omega
    have he : k=⟨0,by simp⟩ := Fin.ext hk
    subst k
    simp [redirect,keep,origin]
  · simp [redirect,keep,hl]
    cases k; rfl

variable [CharZero K]

/-- The exact endpoint statement on the folded stage equations. -/
theorem folded_tracking_step (p r : ℕ) (hp : 2≤p) (c : Fin (m+1) → K)
    (hc : Function.Injective c) (h0 : c 0=0) (hm : p+r≤m)
    (F D : K[X]) (hF : F.natDegree≤p) (hD : D.natDegree≤r) :
    let A := foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1))
    let b := foldedWeights (@redirect (p-1) m) (unrollOutput (primitiveOutput p c) (p-1))
    ∃ Y : TrackingStage (p-1) m → K,
      (∀ i, Y i = F.coeff 0 + (A *ᵥ (fun j => trackingRhs F D ((A*ᵥ1) j) (Y j))) i) ∧
      F.coeff 0 + b ⬝ᵥ (fun j => trackingRhs F D ((A*ᵥ1) j) (Y j))=F.eval 1 := by
  dsimp only
  let A := unroll (primitiveMatrix p c) (p-1)
  let B := foldedMatrix (@redirect (p-1) m) keep A
  let w := unrollOutput (primitiveOutput p c) (p-1)
  let Y := layerValue (L:=p-1) p c F D
  let Z := Y ∘ keep
  let v := fun j => trackingRhs F D ((B*ᵥ1) j) (Z j)
  let u := fun j => trackingRhs F D ((A*ᵥ1) j) (Y j)
  have hres := unroll_respects_redirect (L:=p-1) p c h0
  have hclock : A*ᵥ1 = (B*ᵥ1) ∘ redirect := by
    have hh := mulVec_pullback hres (1 : TrackingStage (p-1) m → K)
    have h1 : (1 : TrackingStage (p-1) m → K) ∘ redirect = (1 : (Σ _ : Fin ((p-1)+1), Fin (m+1)) → K) := rfl
    rw [h1] at hh
    exact hh
  have hY : Z ∘ redirect=Y := by
    funext i
    exact (layer_pullback p c h0 F D i).2
  have hv : v ∘ redirect=u := by
    funext i
    change trackingRhs F D ((B*ᵥ1) (redirect i)) (Z (redirect i)) =
      trackingRhs F D ((A*ᵥ1) i) (Y i)
    rw [congrFun hclock i,←congrFun hY i]
    rfl
  have hac : A*ᵥu=(B*ᵥv) ∘ redirect := by
    rw [←hv]; exact mulVec_pullback hres v
  refine ⟨Z,?_,?_⟩
  · intro i
    have hs := layerValue_stage_equation (L:=p-1) p (by omega) c hc F D (keep i)
    change Z i=F.coeff 0+(A*ᵥu) (keep i) at hs
    rw [hac,Function.comp_apply,redirect_keep] at hs
    exact hs
  · change F.coeff 0 + foldedWeights redirect w ⬝ᵥ v=F.eval 1
    rw [dot_foldedWeights,hv]
    change F.coeff 0 + w ⬝ᵥ u=F.eval 1
    dsimp only [u,A,Y,w]
    rw [←layerClock_eq_nodes p (by omega) c hc,layer_output p hp c F D]
    exact sampled_endpoint_exact p r hp c hc (by simp;omega) F D hF hD


omit [CharZero K] in
/-- A strict tableau determines at most one state vector for any
scalar right-hand side; no Lipschitz or analytic assumption is needed. -/
theorem explicit_stage_unique {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j, i≤j → A i j=0) (f : K → K → K) (y : K)
    (Y Z : Fin s → K)
    (hY : ∀ i, Y i=y+(A*ᵥ(fun j=>f ((A*ᵥ1) j) (Y j))) i)
    (hZ : ∀ i, Z i=y+(A*ᵥ(fun j=>f ((A*ᵥ1) j) (Z j))) i) :
    Y=Z := by
  funext i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    rw [hY i,hZ i]
    congr 1
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · rw [ih j hj]
    · rw [hA i j (le_of_not_gt hj),zero_mul,zero_mul]

/-- The defining property at a literal tableau: the explicit stages
exist uniquely, and every such stage solution returns F(1). -/
def TracksPolynomials {s : ℕ} (p r : ℕ) (A : Matrix (Fin s) (Fin s) K)
    (b : Fin s→K) : Prop :=
  ∀ F D : K[X], F.natDegree≤p → D.natDegree≤r →
    ∃ Y : Fin s→K,
      (∀ i, Y i = F.coeff 0 + (A *ᵥ (fun j => trackingRhs F D ((A*ᵥ1) j) (Y j))) i) ∧
      F.coeff 0 + b ⬝ᵥ (fun j => trackingRhs F D ((A*ᵥ1) j) (Y j))=F.eval 1 ∧
      ∀ Z : Fin s→K,
        (∀ i, Z i = F.coeff 0 + (A *ᵥ (fun j => trackingRhs F D ((A*ᵥ1) j) (Z j))) i) → Z=Y

/-- One and the same finite strict tableau has exactly ordinary order p
and exact polynomial-damping tracking with 1+(p−1)m stages. -/
theorem exists_exact_tracking_tableau (p r : ℕ) (hp : 2≤p) (c : Fin (m+1) → K)
    (hc : Function.Injective c) (h0 : c 0=0) (hm : p+r≤m) :
    ∃ (A : Matrix (Fin (1+(p-1)*m)) (Fin (1+(p-1)*m)) K)
      (b : Fin (1+(p-1)*m) → K),
      (∀ i j,i≤j → A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b ∧
      TracksPolynomials p r A b := by
  let L := p-1
  let B := foldedMatrix (@redirect L m) keep (unroll (primitiveMatrix p c) L)
  let w := foldedWeights (@redirect L m) (unrollOutput (primitiveOutput p c) L)
  have hcard := trackingStage_card L m
  change ∃ (A : Matrix (Fin (1+L*m)) (Fin (1+L*m)) K) (b : Fin (1+L*m)→K),
    (∀ i j,i≤j → A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b ∧ TracksPolynomials p r A b
  rw [←hcard]
  obtain ⟨e,he⟩ := exists_orderedLayerEquiv (J:=fun l : Fin (L+1)=>Fin (if l.val=0 then 1 else m))
  let A := B.submatrix e e
  let b := w ∘ e
  have hA (i j : Fin (Fintype.card (TrackingStage L m))) (hij : i≤j) : A i j=0 :=
    folded_primitive_strict p c _ _ (he i j hij)
  refine ⟨A,b,hA,(TreeOrderEquiv.order_iff e B w p).2 (folded_primitive_order p (by omega) c hc h0 (by omega)),
    fun hn=>folded_primitive_not_next p (by omega) c h0 ((TreeOrderEquiv.order_iff e B w (p+1)).1 hn),?_⟩
  intro F D hF hD
  obtain ⟨Y,hY,hout⟩ := folded_tracking_step p r hp c hc h0 hm F D hF hD
  have action (v : TrackingStage L m → K) : (B*ᵥv) ∘ e=A*ᵥ(v∘e) := by
    funext i
    exact (Equiv.sum_comp e (fun j=>B (e i) j*v j)).symm
  have hclock : (B*ᵥ1) ∘ e=A*ᵥ1 := by
    have hh := action (1 : TrackingStage L m → K)
    exact hh
  let Z := Y ∘ e
  let v := fun j => trackingRhs F D ((B*ᵥ1) j) (Y j)
  have hv : v ∘ e = fun j=>trackingRhs F D ((A*ᵥ1) j) (Z j) := by
    funext j
    change trackingRhs F D (((B*ᵥ1)∘e) j) (Z j)=_
    rw [hclock]
  have hZ : ∀ i, Z i=F.coeff 0+(A*ᵥ(fun j=>trackingRhs F D ((A*ᵥ1) j) (Z j))) i := by
    intro i
    rw [←hv,←action]
    exact hY (e i)
  refine ⟨Z,hZ,?_,fun X hX => explicit_stage_unique A hA (trackingRhs F D) _ X Z hX hZ⟩
  rw [←hv]
  change F.coeff 0 + (∑ j, w (e j)*v (e j))=F.eval 1
  rw [Equiv.sum_comp e (fun j=>w j*v j)]
  exact hout


/-- A choice-free existence statement over every characteristic-zero field.
The consecutive integer clocks supply the required interpolation nodes. -/
theorem exists_exact_tracking (p r : ℕ) (hp : 2≤p) :
    ∃ (A : Matrix (Fin (1+(p-1)*(p+r))) (Fin (1+(p-1)*(p+r))) K)
      (b : Fin (1+(p-1)*(p+r)) → K),
      (∀ i j,i≤j → A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b ∧
      TracksPolynomials p r A b := by
  let c : Fin (p+r+1)→K := fun i => (i.val:K)
  apply exists_exact_tracking_tableau p r hp c
  · intro i j h
    change (i.val:K)=(j.val:K) at h
    apply Fin.ext
    exact_mod_cast h
  · simp [c]
  · exact le_rfl

end
end RKResearch.Certified.PolynomialTracking
