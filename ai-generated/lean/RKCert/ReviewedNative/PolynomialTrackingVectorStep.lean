module

public import RKCert.ReviewedNative.PolynomialTrackingOutput
public import RKCert.ReviewedNative.PolynomialTrackingVector

@[expose] public section
namespace RKResearch.Certified.PolynomialTracking.Vector
open RKResearch FiniteRootedTree Polynomial
open RKResearch.Certified.PolynomialTracking
open RKResearch.Certified.HeightUnroll RKResearch.Certified.CausalStageMerge
open RKResearch.Certified.AlgebraSampling
open scoped Matrix FiniteRootedTree BigOperators
noncomputable section
variable {K : Type*} [Field K] {ν : Type*} {L m : ℕ}

/-- The actual RK stage equations for a coordinate-indexed state space.
No finite-dimensional assumption on the state coordinates is necessary. -/
def Stages {I : Type*} [Fintype I] (A : Matrix I I K)
    (f : K→(ν→K)→ν→K) (y : ν→K) (Y : I→ν→K) : Prop :=
  ∀ i a, Y i a=y a+(A*ᵥ(fun j=>f ((A*ᵥ1) j) (Y j) a)) i

def output {I : Type*} [Fintype I] (A : Matrix I I K) (b : I→K)
    (f : K→(ν→K)→ν→K) (y : ν→K) (Y : I→ν→K) (a : ν) : K :=
  y a+b ⬝ᵥ (fun j=>f ((A*ᵥ1) j) (Y j) a)

theorem stages_unique {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (hA : ∀ i j,i≤j→A i j=0) (f : K→(ν→K)→ν→K)
    (y : ν→K) (Y Z : Fin s→ν→K) (hY : Stages A f y Y) (hZ : Stages A f y Z) :
    Y=Z := by
  funext i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    funext a
    rw [hY i a,hZ i a]
    congr 1
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j < i
    · rw [ih j hj]
    · rw [hA i j (le_of_not_gt hj),zero_mul,zero_mul]

/-- A stage restriction is valid for an arbitrary coupled vector RHS,
not merely for componentwise independent scalar equations. -/
theorem stages_restrict {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I K) (e : J↪I)
    (closed : ∀ i : J, ∀ j ∉ Set.range e,A (e i) j=0)
    (f : K→(ν→K)→ν→K) (y : ν→K) (Y : I→ν→K)
    (hY : Stages A f y Y) :
    Stages (A.submatrix e e) f y (Y∘e) := by
  have hc : A.submatrix e e*ᵥ1=(A*ᵥ1)∘e :=
    StageRestriction.mulVec_principal e closed (1 : I→K)
  intro i a
  rw [hc]
  change Y (e i) a = y a+(A.submatrix e e*ᵥ
    ((fun j=>f ((A*ᵥ1) j) (Y j) a)∘e)) i
  rw [StageRestriction.mulVec_principal e closed]
  exact hY (e i) a

theorem output_restrict {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I K) (b : I→K) (e : J↪I)
    (closed : ∀ i : J, ∀ j ∉ Set.range e,A (e i) j=0)
    (zero : ∀ j ∉ Set.range e,b j=0)
    (f : K→(ν→K)→ν→K) (y : ν→K) (Y : I→ν→K) (a : ν) :
    output (A.submatrix e e) (b∘e) f y (Y∘e) a=output A b f y Y a := by
  have hc : A.submatrix e e*ᵥ1=(A*ᵥ1)∘e :=
    StageRestriction.mulVec_principal e closed (1 : I→K)
  unfold output
  rw [hc]
  congr 1
  exact Fintype.sum_of_injective e e.injective _ _
    (fun i hi=>by rw [zero i hi,zero_mul]) (fun _=>rfl)

section Fold
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Transport actual stage states and output through any exact stage fold. -/
theorem stages_fold (A : Matrix I I K) (π : I→J) (keep : J→I)
    (hr : Respects A π keep) (hk : ∀ i,π (keep i)=i)
    (f : K→(ν→K)→ν→K) (y : ν→K) (Y : I→ν→K)
    (hy : (Y∘keep)∘π=Y) (hY : Stages A f y Y) :
    Stages (foldedMatrix π keep A) f y (Y∘keep) := by
  let B := foldedMatrix π keep A
  have hc : A*ᵥ1=(B*ᵥ1)∘π := mulVec_pullback hr (1 : J→K)
  intro i a
  have hs := hY (keep i) a
  have hv : (fun j=>f ((B*ᵥ1) j) ((Y∘keep) j) a)∘π =
    fun j=>f ((A*ᵥ1) j) (Y j) a := by
    funext j
    change f (((B*ᵥ1)∘π) j) (((Y∘keep)∘π) j) a=_
    rw [←hc,hy]
  rw [←hv,mulVec_pullback hr,Function.comp_apply,hk] at hs
  exact hs

theorem output_fold (A : Matrix I I K) (b : I→K) (π : I→J) (keep : J→I)
    (hr : Respects A π keep)
    (f : K→(ν→K)→ν→K) (y : ν→K) (Y : I→ν→K)
    (hy : (Y∘keep)∘π=Y) (a : ν) :
    output (foldedMatrix π keep A) (foldedWeights π b) f y (Y∘keep) a =
      output A b f y Y a := by
  have hc : A*ᵥ1=((foldedMatrix π keep A)*ᵥ1)∘π :=
    mulVec_pullback hr (1 : J→K)
  unfold output
  rw [dot_foldedWeights]
  have hv : (fun j=>f ((foldedMatrix π keep A*ᵥ1) j) ((Y∘keep) j) a)∘π =
      fun j=>f ((A*ᵥ1) j) (Y j) a := by
    funext j
    change f (((foldedMatrix π keep A*ᵥ1)∘π) j) (((Y∘keep)∘π) j) a=_
    rw [←hc,hy]
  rw [hv]
end Fold

def initial (F : ν→K[X]) : ν→K := fun a=>(F a).coeff 0

def vectorRhs (F : ν→K[X]) (f : K→(ν→K)→ν→K) (x : K) (y : ν→K) (a : ν) : K :=
  (F a).derivative.eval x+f x (y-evalVector F x) a

def layerVector (p : ℕ) (c : Fin (m+1)→K) (F : ν→K[X])
    (f : K→(ν→K)→ν→K) (i : Σ _ : Fin (L+1),Fin (m+1)) : ν→K :=
  if i.1.val=0 then initial F else sampledVector p c F f (i.1.val-1) i.2

theorem sampledVector_zero (p : ℕ) (c : Fin (m+1)→K) (h0 : c 0=0)
    (F : ν→K[X]) (f : K→(ν→K)→ν→K) (n : ℕ) :
    sampledVector p c F f n 0=initial F := by
  funext a
  cases n with
  | zero=>simp [sampledVector,h0,initial]
  | succ n=>
    simp only [sampledVector,h0]
    rw [sampledPrimitive_eval]
    simp [primitiveRow_zero,initial]

theorem vectorRhs_origin (F : ν→K[X]) (f : K→(ν→K)→ν→K)
    (hf : f 0 0=0) (a : ν) : vectorRhs F f 0 (initial F) a=(F a).coeff 1 := by
  have he : evalVector F 0=initial F := by funext j; simp [evalVector,initial,←coeff_zero_eq_eval_zero]
  rw [vectorRhs,he,sub_self,hf,Pi.zero_apply,add_zero,←coeff_zero_eq_eval_zero,coeff_derivative]
  simp

theorem layerVector_stages (p : ℕ) (hp : 1≤p) (c : Fin (m+1)→K)
    (hc : Function.Injective c) (F : ν→K[X]) (f : K→(ν→K)→ν→K)
    (hf : f 0 0=0) :
    Stages (unroll (primitiveMatrix p c) L) (vectorRhs F f) (initial F) (layerVector p c F f) := by
  unfold Stages
  rw [←layerClock_eq_nodes p hp c hc]
  rintro ⟨l,k⟩ a
  by_cases hl : l.val=0
  · rw [unroll_action_zero _ _ _ hl]
    simp [layerVector,hl]
  · let j : Fin (L+1) := ⟨l.val-1,by have :=l.isLt;omega⟩
    have hj : l.val=j.val+1 := by change l.val=l.val-1+1;omega
    rw [unroll_action _ _ l j hj]
    by_cases hj0 : j.val=0
    · have h1 : l.val-1=0 := by omega
      simp only [layerVector,layerClock,hl,hj0,ite_true,ite_false,h1,sampledVector,
        vectorRhs_origin F f hf,Matrix.mulVec,dotProduct,primitiveMatrix,initial]
      rw [←Finset.sum_mul,primitiveRow_sum p hp c hc (by simp)]
      ring
    · have h1 : l.val-1=(j.val-1)+1 := by omega
      simp only [layerVector,layerClock,hl,hj0,ite_false,h1,sampledVector]
      rw [sampledPrimitive_eval]
      simp only [Matrix.mulVec,dotProduct,primitiveMatrix,vectorRhs,initial]

theorem layerVector_pullback (p : ℕ) (c : Fin (m+1)→K) (h0 : c 0=0)
    (F : ν→K[X]) (f : K→(ν→K)→ν→K) :
    ((layerVector (L:=L) p c F f ∘ keep)∘redirect)=layerVector p c F f := by
  funext i
  rcases i with ⟨l,k⟩
  change layerVector p c F f (keep (redirect ⟨l,k⟩))=_
  by_cases hi : l.val=0 ∨ k.val=0
  · rw [redirect,dite_eq_left hi]
    rcases hi with hl|hk
    · simp [keep,origin,layerVector,hl]
    · have he : k=0 := Fin.ext hk
      subst k
      by_cases hl : l.val=0
      · simp [keep,origin,layerVector,hl]
      · simp [keep,origin,layerVector,hl,sampledVector_zero p c h0]
  · have h1 : l.val≠0 := fun e=>hi (Or.inl e)
    have h2 : k.val≠0 := fun e=>hi (Or.inr e)
    have he : keep (redirect (⟨l,k⟩ : Σ _ : Fin (L+1),Fin (m+1)))=⟨l,k⟩ := by
      rw [redirect,dite_eq_right hi]
      simp only [keep,h1]
      congr 1
      exact Fin.ext (by simp;omega)
    rw [he]

theorem layerVector_output (p : ℕ) (hp : 2≤p) (c : Fin (m+1)→K) (hc : Function.Injective c)
    (b : Fin (m+1)→K) (F : ν→K[X]) (f : K→(ν→K)→ν→K) (a : ν) :
    output (unroll (primitiveMatrix p c) (p-1)) (unrollOutput b (p-1))
      (vectorRhs F f) (initial F) (layerVector p c F f) a =
    (F a).coeff 0+∑ j,b j*vectorRhs F f (c j) (sampledVector p c F f (p-2) j) a := by
  let l : Fin ((p-1)+1) := ⟨p-1,by omega⟩
  unfold output
  rw [←layerClock_eq_nodes p (by omega) c hc,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single l]
  · have hl : l.val≠0 := by dsimp [l];omega
    have hs : l.val-1=p-2 := by dsimp [l];omega
    simp [unrollOutput,l,layerClock,layerVector,hl,hs,initial]
  · intro j _ hj
    have hn : j.val≠p-1 := fun h=>hj (Fin.ext h)
    simp [unrollOutput,hn]
  · simp

variable [CharZero K]

/-- The same degree moments preserve every coordinate of a coupled RHS. -/
theorem vector_output_endpoint (p M : ℕ) (hp : 2≤p) (hM : p≤M)
    (c : Fin (m+1)→K) (hc : Function.Injective c) (hm : M≤m)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) M)
    (F : ν→K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (N : (ν→K[X])→ν→K[X]) (f : K→(ν→K)→ν→K)
    (hdeg : ∀ E, (∀ a,(E a).natDegree≤p) → ∀ a,(N E a).natDegree≤M)
    (heval : ∀ E x a,(N E a).eval x=f x (evalVector E x) a)
    (hsmall : ∀ k E, Small k E → Small k (N E)) (a : ν) :
    (F a).coeff 0+∑ j,b j*vectorRhs F f (c j) (sampledVector p c F f (p-2) j) a =
      (F a).eval 1 := by
  have hs := sampledVector_exact p M (by omega) hM c hc (by simp;omega) F hF N f hdeg heval (p-2)
  let P := (F a).derivative+N (iterateVector p F N (p-2)-F) a
  have he (j : Fin (m+1)) : vectorRhs F f (c j) (sampledVector p c F f (p-2) j) a=P.eval (c j) := by
    rw [hs]
    simp only [vectorRhs,P,eval_add,heval,evalVector_sub]
  have hd : P.natDegree≤M := by
    apply (natDegree_add_le _ _).trans
    refine max_le (by have h:=natDegree_derivative_le (F a);have hh:=hF a;omega) (hdeg _ ?_ a)
    intro u
    exact (natDegree_sub_le _ _).trans (max_le (iterateVector_degree p (by omega) F N _ u) (hF u))
  have h := sameMoments_eval c b (primitiveOutput p c) M hb P hd
  simp only [←he] at h
  rw [h]
  have hh := sampledVector_endpoint p M hp hM c hc (by simp;omega) F hF N f hdeg heval hsmall a
  rw [sampledPrimitive_eval] at hh
  exact hh

/-- One tableau can be used for all vector fields in the prescribed residual
class. The conditions are stated on the polynomial operator and its
pointwise realization; no commutativity of the operator is assumed. -/
def TracksVector {s : ℕ} (p M : ℕ) (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) : Prop :=
  ∀ (F : ν→K[X]), (∀ a,(F a).natDegree≤p) →
    ∀ (N : (ν→K[X])→ν→K[X]) (f : K→(ν→K)→ν→K),
      (∀ E, (∀ a,(E a).natDegree≤p) → ∀ a,(N E a).natDegree≤M) →
      (∀ E x a,(N E a).eval x=f x (evalVector E x) a) →
      (∀ k E, Small k E → Small k (N E)) →
      ∃ Y : Fin s→ν→K,
        Stages A (vectorRhs F f) (initial F) Y ∧
        (∀ a,output A b (vectorRhs F f) (initial F) Y a=(F a).eval 1) ∧
        ∀ Z, Stages A (vectorRhs F f) (initial F) Z → Z=Y

/-- The compressed scalar tableau also has exact coupled vector
tracking, with the same interpolation budget and terminal moments. -/
theorem compressed_vector_tracking (p M : ℕ) (hp : 2≤p) (hM : p≤M)
    (c : Fin (m+1)→K) (hc : Function.Injective c) (h0 : c 0=0) (hm : M≤m)
    (b : Fin (m+1)→K) (hb : SameMoments c b (primitiveOutput p c) M)
    {s : ℕ} (e : Fin s↪TrackingStage (p-1) m)
    (hmono : ∀ i j : Fin s,i≤j→(e i).1≤(e j).1)
    (he : ∀ j : TrackingStage (p-1) m,j.1.val<p-1→j∈Set.range e)
    (hz : ∀ j∉Set.range e,foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1)) j=0) :
    let A := (foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1))).submatrix e e
    let w := foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1))∘e
    (∀ i j,i≤j→A i j=0) ∧ HasOrder p A w ∧ ¬ HasOrder (p+1) A w ∧
      TracksVector (ν:=ν) p M A w := by
  dsimp only
  let U := unroll (primitiveMatrix p c) (p-1)
  let B := foldedMatrix (@redirect (p-1) m) keep U
  let w := foldedWeights (@redirect (p-1) m) (unrollOutput b (p-1))
  let A := B.submatrix e e
  have hbudget : p+(M-p)=M := by omega
  have hb' : SameMoments c b (primitiveOutput p c) (p+(M-p)) := by rwa [hbudget]
  obtain ⟨hA,ho,hn,_⟩ := compressed_tracking_tableau p (M-p) hp c hc h0 (by omega) b hb' e hmono he hz
  refine ⟨hA,ho,hn,?_⟩
  intro F hF N f hdeg heval hsmall
  have hf : f 0 0=0 := by
    funext a
    have hv := hsmall 1 (0 : ν→K[X]) (by intro a n h; simp) a 0 (by decide)
    have hh := heval (0 : ν→K[X]) 0 a
    have he0 : evalVector (0 : ν→K[X]) 0=0 := by funext j; simp [evalVector]
    rw [he0,←coeff_zero_eq_eval_zero,hv] at hh
    exact hh.symm
  let Y := layerVector (L:=p-1) p c F f
  let Z := Y∘keep
  have hs : Stages U (vectorRhs F f) (initial F) Y := layerVector_stages p (by omega) c hc F f hf
  have hr := unroll_respects_redirect (L:=p-1) p c h0
  have hy : Z∘redirect=Y := layerVector_pullback p c h0 F f
  have hZ : Stages B (vectorRhs F f) (initial F) Z :=
    stages_fold U redirect keep hr redirect_keep (vectorRhs F f) (initial F) Y hy hs
  have hclosed (i : Fin s) (j : TrackingStage (p-1) m) (hj : j∉Set.range e) : B (e i) j=0 := by
    apply folded_primitive_strict
    have hn : ¬ j.1.val<p-1 := fun h=>hj (he j h)
    change (e i).1.val≤j.1.val
    have := (e i).1.isLt
    omega
  have hW := stages_restrict B e hclosed (vectorRhs F f) (initial F) Z hZ
  refine ⟨Z∘e,hW,?_,fun W hW' => stages_unique A hA _ _ W (Z∘e) hW' hW⟩
  intro a
  rw [output_restrict B w e hclosed hz (vectorRhs F f) (initial F) Z a]
  rw [output_fold U (unrollOutput b (p-1)) redirect keep hr (vectorRhs F f) (initial F) Y hy a]
  rw [layerVector_output p hp c hc b F f a]
  exact vector_output_endpoint p M hp hM c hc hm b hb F hF N f hdeg heval hsmall a

/-- Uniform actual-stage construction over every characteristic-zero
field. For a polynomial nonlinearity of degree d and time degree r,
take M=dp+r. For arbitrary noncommuting matrix polynomials M=p+r. -/
theorem exists_vector_tracking (p M : ℕ) (hp : 2≤p) (hM : p≤M) :
    ∃ (A : Matrix (Fin (1+(p-1)*M)) (Fin (1+(p-1)*M)) K)
      (b : Fin (1+(p-1)*M)→K),
      (∀ i j,i≤j→A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b ∧
      TracksVector (ν:=ν) p M A b := by
  let c : Fin (M+1)→K := fun i=>(i.val:K)
  have hc : Function.Injective c := by
    intro i j h
    change (i.val:K)=(j.val:K) at h
    apply Fin.ext
    exact_mod_cast h
  have hcard := trackingStage_card (p-1) M
  rw [←hcard]
  obtain ⟨e,he⟩ := exists_orderedLayerEquiv (J:=fun l : Fin ((p-1)+1)=>Fin (if l.val=0 then 1 else M))
  obtain H := compressed_vector_tracking (ν:=ν) p M hp hM c hc (by simp [c]) le_rfl
    (primitiveOutput p c) (fun d hd=>rfl) e.toEmbedding he
    (fun j hj=>e.surjective j)
    (fun j hj=>False.elim (hj (e.surjective j)))
  exact ⟨_,_,H⟩

omit [CharZero K] in
/-- Specialize the structural filtration theorem to finite sums of
positive-degree residual monomials with polynomial time coefficients. -/
theorem track_polynomial_residual {s p r d : ℕ} {σ : Type*} [Fintype σ]
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (h : TracksVector (ν:=ν) p (d*p+r) A b)
    (F : ν→K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (B : ν→σ→K[X]) (factors : σ→List ν)
    (hn : ∀ j,factors j≠[]) (hB : ∀ a j,(B a j).natDegree≤r)
    (hd : ∀ j,(factors j).length≤d) :
    ∃ Y : Fin s→ν→K,
      Stages A (vectorRhs F (evalResidual B factors)) (initial F) Y ∧
      (∀ a,output A b (vectorRhs F (evalResidual B factors)) (initial F) Y a=(F a).eval 1) ∧
      ∀ Z,Stages A (vectorRhs F (evalResidual B factors)) (initial F) Z→Z=Y :=
  h F hF (polynomialResidual B factors) (evalResidual B factors)
    (residual_degree p r d B factors hB hd) (eval_residual B factors)
    (residual_small B factors hn)

omit [CharZero K] in
/-- Matrix damping of arbitrary finite dimension, including polynomial
matrices whose values at different times do not commute. -/
theorem track_matrix_residual {s p r : ℕ} [Fintype ν]
    (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K)
    (h : TracksVector (ν:=ν) p (p+r) A b)
    (F : ν→K[X]) (hF : ∀ a,(F a).natDegree≤p)
    (D : ν→ν→K[X]) (hD : ∀ a j,(D a j).natDegree≤r) :
    let f := fun x (e : ν→K) a=>∑ j,(D a j).eval x*e j
    ∃ Y : Fin s→ν→K,
      Stages A (vectorRhs F f) (initial F) Y ∧
      (∀ a,output A b (vectorRhs F f) (initial F) Y a=(F a).eval 1) ∧
      ∀ Z,Stages A (vectorRhs F f) (initial F) Z→Z=Y := by
  have h' : TracksVector (ν:=ν) p (1*p+r) A b := by simpa using h
  have H := track_polynomial_residual A b h' F hF D (fun j=>[j]) (by simp) hD (by simp)
  have he : evalResidual D (fun j=>[j])=(fun x (e : ν→K) a=>∑ j,(D a j).eval x*e j) := by
    funext x e a
    simp [evalResidual]
  rw [he] at H
  exact H

end
end RKResearch.Certified.PolynomialTracking.Vector
