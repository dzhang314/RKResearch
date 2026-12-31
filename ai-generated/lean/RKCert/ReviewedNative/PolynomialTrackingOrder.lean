module

public import RKCert.ReviewedNative.PolynomialTracking
public import RKCert.ReviewedNative.HeightUnroll
public import RKCert.ReviewedNative.CausalStageMerge

@[expose] public section

namespace RKResearch.Certified.PolynomialTracking
open RKResearch FiniteRootedTree Polynomial
open RKResearch.Certified.Graded RKResearch.Certified.HeightUnroll
open scoped Matrix FiniteRootedTree BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

/-- The integrated cardinal rows reproduce paid monomial primitives
with no approximation at the interpolation nodes or output clock. -/
theorem primitiveRow_monomial (p : ℕ) (c : Fin m → K)
    (hc : Function.Injective c) (d : ℕ) (hd : d<p) (hm : d<m) (x : K) :
    ((d+1:ℕ):K) * (∑ j, primitiveRow p c x j * c j ^ d) = x^(d+1) := by
  have h := sampledPrimitive_eval p c (fun j => c j ^ d) x
  rw [← h]
  have he := sampledPrimitive_exact p c hc ((X:K[X])^d)
    (lt_of_le_of_lt (natDegree_X_pow_le d) (by simpa using hm))
  simp only [eval_pow,eval_X] at he
  rw [he]
  have hf : integrate p ((X:K[X])^d) = monomial (d+1) (((d+1:ℕ):K)⁻¹) := by
    ext n
    cases n with
    | zero => simp [coeff_monomial]
    | succ n =>
      rw [coeff_integrate_succ]
      by_cases hnd : n=d
      · subst n; simp [hd,coeff_X_pow,div_eq_mul_inv]
      · simp [coeff_X_pow,coeff_monomial,hnd] <;> exact fun h => (hnd h.symm).elim
  rw [hf,eval_monomial,←mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),one_mul]

def primitiveMatrix (p : ℕ) (c : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  fun i j => primitiveRow p c (c i) j

def primitiveOutput (p : ℕ) (c : Fin m → K) : Fin m → K :=
  primitiveRow p c 1

/-- The unrolled tableau is obtained from a polynomial quadrature
block whose normalized weight columns are exactly clock monomials. -/
theorem primitiveMatrix_normTree (p : ℕ) (c : Fin m → K)
    (hc : Function.Injective c) (hm : p≤m) (t : FiniteRootedTree)
    (ht : (t.order:ℕ)≤p) :
    normTree (primitiveMatrix p c) t = fun i => c i^((t.order:ℕ)-1) := by
  induction t with
  | leaf => funext i; simp
  | butcherProduct a u ha hu =>
    have htotal : (a.order:ℕ)+(u.order:ℕ)≤p := by simpa only [order,PNat.add_coe] using ht
    have hap := a.order.pos
    have hup := u.order.pos
    let A := primitiveMatrix p c
    have ha' := ha (by omega)
    have hu' := hu (by omega)
    have hbranch (i : Fin m) :
        ((u.factorial:ℕ):K)*(A*ᵥΦ u A) i = c i^(u.order:ℕ) := by
      have h := primitiveRow_monomial p c hc ((u.order:ℕ)-1) (by omega) (by omega) (c i)
      have hd : (u.order:ℕ)-1+1=(u.order:ℕ) := by omega
      rw [hd] at h
      have hh : ((u.order:ℕ):K) * (A*ᵥnormTree A u) i = c i^(u.order:ℕ) := by
        dsimp only [A]
        rw [hu']
        exact h
      simpa only [normTree,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,
        factorial,PNat.mul_coe,Nat.cast_mul,mul_assoc] using hh
    funext i
    have hfirst : ((a.forestFactorial:ℕ):K)*Φ a A i=c i^((a.order:ℕ)-1) := by
      simpa only [normTree,Pi.smul_apply,smul_eq_mul,A] using congrFun ha' i
    calc
      _ = (((a.forestFactorial:ℕ):K)*Φ a A i)*(((u.factorial:ℕ):K)*(A*ᵥΦ u A) i) := by
        simp only [normTree,Pi.smul_apply,smul_eq_mul,forestFactorial,PNat.mul_coe,
          Nat.cast_mul,Φ,Pi.mul_apply,A,factorial]
        exact mul_mul_mul_comm _ _ _ _
      _ = c i^((a.order:ℕ)-1)*c i^(u.order:ℕ) := by rw [hfirst,hbranch]
      _ = _ := by rw [←pow_add]; congr 1; simp only [order,PNat.add_coe]; omega

theorem primitiveMatrix_order (p : ℕ) (c : Fin m → K)
    (hc : Function.Injective c) (hm : p≤m) :
    HasOrder p (primitiveMatrix p c) (primitiveOutput p c) := by
  intro t ht
  have ht0 := t.order.pos
  have he := primitiveMatrix_normTree p c hc hm t ht
  have hh := primitiveRow_monomial p c hc ((t.order:ℕ)-1) (by omega) (by omega) 1
  have hdeg : (t.order:ℕ)-1+1=(t.order:ℕ) := by omega
  rw [hdeg,one_pow] at hh
  have h : ((t.order:ℕ):K)*(primitiveOutput p c ⬝ᵥ normTree (primitiveMatrix p c) t)=1 := by
    rw [he]; exact hh
  simpa only [normTree,dotProduct,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    factorial,PNat.mul_coe,Nat.cast_mul,mul_assoc,mul_left_comm,mul_comm] using h


open RKResearch.FiniteSeries

theorem treeHeight_lt_order (t : FiniteRootedTree) :
    treeHeight t < (t.order:ℕ) := by
  induction t with
  | leaf => decide
  | butcherProduct a u ha hu =>
    have ha0 := a.order.pos
    have hu0 := u.order.pos
    simp only [treeHeight,order,PNat.add_coe,max_lt_iff]
    omega

/-- Unrolling the polynomial quadrature block through p−1 levels pays
every order-p tree, even when the block itself is implicit. -/
theorem unrolled_primitive_order (p : ℕ) (hp : 1≤p) (c : Fin m → K)
    (hc : Function.Injective c) (hm : p≤m) :
    HasOrder p (unroll (primitiveMatrix p c) (p-1)) (unrollOutput (primitiveOutput p c) (p-1)) := by
  intro t ht
  rw [unroll_elementary, ite_eq_left (show treeHeight t≤p-1 by have := treeHeight_lt_order t; omega)]
  exact primitiveMatrix_order p c hc hm t ht


open RKResearch.Certified.CausalStageMerge RKResearch.Certified.AlgebraSampling

/-- Keep one zero stage initially and m nonzero nodes per later layer. -/
abbrev TrackingStage (L m : ℕ) := Σ l : Fin (L+1), Fin (if l.val=0 then 1 else m)

def origin (L m : ℕ) : TrackingStage L m := ⟨0,⟨0,by simp⟩⟩

def redirect {L m : ℕ} (i : Σ _ : Fin (L+1), Fin (m+1)) : TrackingStage L m :=
  if h : i.1.val=0 ∨ i.2.val=0 then origin L m
  else ⟨i.1,⟨i.2.val-1,by
    have hi := i.2.isLt
    have h1 : i.1.val≠0 := fun e=>h (Or.inl e)
    have h2 : i.2.val≠0 := fun e=>h (Or.inr e)
    simp only [h1,ite_false]; omega⟩⟩

def keep {L m : ℕ} (i : TrackingStage L m) : Σ _ : Fin (L+1), Fin (m+1) :=
  ⟨i.1,if h : i.1.val=0 then 0 else ⟨i.2.val+1,by
    have hi := i.2.isLt
    simp only [h,ite_false] at hi
    omega⟩⟩

theorem redirect_early {L m : ℕ} (i : Σ _ : Fin (L+1), Fin (m+1)) :
    (redirect i).1.val ≤ i.1.val := by
  unfold redirect
  split <;> simp [origin]

theorem trackingStage_card (L m : ℕ) :
    Fintype.card (TrackingStage L m)=1+L*m := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_succ,Fin.val_zero,ite_true,Fin.val_succ,
    Nat.succ_ne_zero,ite_false,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Fintype.card_fin]
  simp

omit [CharZero K] in
/-- All literal zero rows are redirected to the initial origin. The
remaining rows and their predecessor blocks are unchanged. -/
theorem unroll_respects_redirect {L m : ℕ} (p : ℕ) (c : Fin (m+1) → K)
    (h0 : c 0=0) :
    Respects (unroll (primitiveMatrix p c) L) (@redirect L m) keep := by
  let A := unroll (primitiveMatrix p c) L
  have rows (i j : Σ _ : Fin (L+1), Fin (m+1)) :
      A i j = A (keep (redirect i)) j := by
    rcases i with ⟨l,k⟩
    by_cases hi : l.val=0 ∨ k.val=0
    · have hz : A ⟨l,k⟩ j=0 := by
        rcases hi with h|h
        · simp [A,unroll,sampledLayers,h]
        · have he : k=0 := Fin.ext h
          simp [A,unroll,sampledLayers,sampleMatrix,primitiveMatrix,he,h0,primitiveRow_zero]
      rw [hz,redirect,dite_eq_left hi]
      simp [keep,origin,A,unroll,sampledLayers]
    · have h1 : l.val≠0 := fun e=>hi (Or.inl e)
      have h2 : k.val≠0 := fun e=>hi (Or.inr e)
      have he : keep (redirect (⟨l,k⟩ : Σ _ : Fin (L+1), Fin (m+1)))=⟨l,k⟩ := by
        rw [redirect,dite_eq_right hi]
        simp only [keep,h1]
        congr 1
        exact Fin.ext (by simp; omega)
      rw [he]
  intro i k
  unfold foldedMatrix
  apply Finset.sum_congr rfl
  intro j _
  exact rows i j

theorem folded_primitive_order (p : ℕ) (hp : 1≤p) (c : Fin (m+1) → K)
    (hc : Function.Injective c) (h0 : c 0=0) (hm : p≤m+1) :
    HasOrder p
      (foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1)))
      (foldedWeights (@redirect (p-1) m) (unrollOutput (primitiveOutput p c) (p-1))) :=
  (hasOrder_iff_folded (unroll_respects_redirect p c h0) _ p).mp
    (unrolled_primitive_order p hp c hc hm)


theorem treeHeight_tallTree (n : ℕ+) : treeHeight (tallTree n)=(n:ℕ)-1 := by
  induction n with
  | one => rfl
  | succ n ih =>
    unfold tallTree at ih ⊢
    simp only [PNat.recOn_succ,treeHeight_unary,ih,PNat.add_coe,PNat.one_coe]
    have h := n.pos
    omega

/-- No tree above the depth cutoff can have a nonzero elementary
weight; in particular the next tall order condition fails. -/
theorem folded_primitive_not_next (p : ℕ) (hp : 1≤p) (c : Fin (m+1) → K)
    (h0 : c 0=0) :
    ¬ HasOrder (p+1)
      (foldedMatrix (@redirect (p-1) m) keep (unroll (primitiveMatrix p c) (p-1)))
      (foldedWeights (@redirect (p-1) m) (unrollOutput (primitiveOutput p c) (p-1))) := by
  intro h
  have he := (hasOrder_iff_folded (unroll_respects_redirect p c h0) _ (p+1)).mpr h
  have hf := he (tallTree p.succPNat) (by simp)
  rw [unroll_elementary,ite_eq_right (by rw [treeHeight_tallTree]; simp; omega),mul_zero] at hf
  exact zero_ne_one hf

omit [CharZero K] in
/-- Pure chronological structure survives the contraction because every
redirect moves to the same or an earlier layer. -/
theorem folded_primitive_strict {L m : ℕ} (p : ℕ) (c : Fin (m+1) → K)
    (i j : TrackingStage L m) (hij : i.1≤j.1) :
    foldedMatrix (@redirect L m) keep (unroll (primitiveMatrix p c) L) i j=0 := by
  unfold foldedMatrix
  apply Finset.sum_eq_zero
  intro k hk
  have he := (Finset.mem_filter.mp hk).2
  have hk' := redirect_early k
  rw [he] at hk'
  apply sampledLayers_block_strict
  exact hij.trans hk'

/-- The shared-origin tableau has the claimed stage count, with a
chronological Fin indexing and strict triangularity. -/
theorem exists_tracking_order (p : ℕ) (hp : 1≤p) (c : Fin (m+1) → K)
    (hc : Function.Injective c) (h0 : c 0=0) (hm : p≤m+1) :
    ∃ (A : Matrix (Fin (1+(p-1)*m)) (Fin (1+(p-1)*m)) K)
      (b : Fin (1+(p-1)*m) → K), (∀ i j,i≤j → A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b := by
  let L := p-1
  let B := foldedMatrix (@redirect L m) keep (unroll (primitiveMatrix p c) L)
  let w := foldedWeights (@redirect L m) (unrollOutput (primitiveOutput p c) L)
  have hB (i j : TrackingStage L m) (hij : i.1≤j.1) : B i j=0 :=
    folded_primitive_strict p c i j hij
  have hcard := trackingStage_card L m
  change ∃ (A : Matrix (Fin (1+L*m)) (Fin (1+L*m)) K) (b : Fin (1+L*m) → K),
    (∀ i j,i≤j → A i j=0) ∧ HasOrder p A b ∧ ¬ HasOrder (p+1) A b
  rw [←hcard]
  obtain ⟨e,he⟩ := exists_orderedLayerEquiv (J:=fun l : Fin (L+1)=>Fin (if l.val=0 then 1 else m))
  refine ⟨B.submatrix e e,w∘e,fun i j hij=>hB _ _ (he i j hij),?_⟩
  refine ⟨(TreeOrderEquiv.order_iff e B w p).2 (folded_primitive_order p hp c hc h0 hm),?_⟩
  exact fun h=>folded_primitive_not_next p hp c h0 ((TreeOrderEquiv.order_iff e B w (p+1)).1 h)

end
end RKResearch.Certified.PolynomialTracking
