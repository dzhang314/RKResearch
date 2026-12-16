module

public import RKCert.ReviewedNative.SDIRKProtectedCopyLift
public import RKCert.ReviewedNative.PaidPinnedClockQuadrature
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Paid Hilbert seeds and exact reflected endpoints -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail NewtonTail Polynomial
  MixedMomentSampleDecoder ParametricNodalMoments PaidPinnedClockQuadrature
open scoped Matrix Polynomial

/-- The no-sample instance of the actual paid decoder, using only the
true old Hilbert moments. No stage-local purity is required. -/
theorem exists_paidHilbertDecoder {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {q : ℕ}
    (hold : HasOrder (2*q+1) A b) (paid : ((2*q+1).factorial : K) ≠ 0) :
    ∃ D : Matrix (Fin (q+1)) ι K, IsDecoder A q D := by
  let sample : Empty → ι := Empty.elim
  let S : Finset Empty := Finset.univ
  let H := sampleGram S (clocks A ∘ sample) q
  have row (i j : Fin (q+1)) : H i j = 1 / ((i.val+j.val+1 : ℕ) : K) := by
    have empty : S = ∅ := by simp [S]
    simp [H,sampleGram,empty,Lagrange.nodal_eq,inverseIndexMass_X_pow]
  have inj : Function.Injective H.mulVec := (injective_iff_map_eq_zero H.mulVecLin).mpr <| by
    intro v hz
    apply paid_shiftedHilbert_kernel (r:=q) (m:=2*q+1) 1 (by decide) le_rfl
      (fun _ pos bound => natCast_ne_zero_of_paid_factorial paid pos bound)
    intro i
    have h : (∑ j : Fin (q+1), H i j * v j) = 0 := congrFun hz i
    simpa only [row,one_div,one_mul,div_eq_mul_inv,mul_comm] using h
  have Hunit : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj)
  exact exists_paid_decoder_of_sampleGram hold paid (r:=q) (fun j => by have := j.isLt; omega)
    sample (fun i => i.elim) (fun i => i.elim) (by simp) Hunit

/-- A missed next clock moment refutes the cleared next bush over any
field, including the case where its size is zero in the field. -/
theorem not_hasOrder_succ_of_paidMomentDefect {ι K : Type*} [Fintype ι] [Field K]
    {A : Matrix ι ι K} {b : ι → K} {p : ℕ}
    (bad : TwoOrderMomentTail.read b (clocks A) p 1 ≠ 1 / ((p+1 : ℕ) : K)) :
    ¬HasOrder (p+1) A b := by
  intro h
  have next := h.hasQuadratureOrder p (Nat.lt_succ_self _)
  change ((p+1 : ℕ) : K) * (b ⬝ᵥ (clocks A)^p) = 1 at next
  have unit : ((p+1 : ℕ) : K) ≠ 0 := by
    intro no
    rw [no,zero_mul] at next
    exact zero_ne_one next
  apply bad
  rw [read_eq_moment_of_field,one_mul]
  exact (eq_div_iff unit).mpr (by simpa only [mul_comm] using next)

/-- Complete the same exact reflected tail from its actual lower
ordinary order, decoder, and prescribed scalar weights. Only the
pin weights must be nonzero; the number of free slots is independent
of the paid quadrature degree. -/
theorem exists_paidExactReflectedOfDecodedWeights
    {K : Type*} [Field K] {old p q a f : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (oldOrder : HasOrder (p-2) A b)
    (width : q+a<p) (split : p≤2*(q+1)+2) (range : p≤(q+1)+a+1)
    (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0)
    (D : Matrix (Fin (q+1)) (Fin old) K) (decode : IsDecoder A q D)
    (γ : K) (diagPaid : γ ≠ 0) (oldLower : A.IsLowerTriangular) (oldDiag : ∀ i, A i i=γ)
    (x : Fin f → K) (w : Fin f ⊕ Fin a → K) (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j<p, TwoOrderMomentTail.read w (Sum.elim x (reflectedSite γ)) j 1 = 1/((j+1 : ℕ) : K))
    (bad : TwoOrderMomentTail.read w (Sum.elim x (reflectedSite γ)) p 1 ≠ 1/((p+1 : ℕ) : K)) :
    ∃ (A' : Matrix (Fin (old+(f+a))) (Fin (old+(f+a))) K)
      (b' : Fin (old+(f+a)) → K), A'.IsLowerTriangular ∧ (∀ i, A' i i=γ) ∧
        HasOrder p A' b' ∧ ¬HasOrder (p+1) A' b' := by
  let c : Fin f ⊕ Fin a → K := Sum.elim x (reflectedSite γ)
  let E : Matrix (Fin f) (Fin f) K := 0
  let Uhead := decodedBaseFeed x (γ • 1 + E) D
  have early := decodedBaseFeed_hits_column decode (γ • 1 + E) x
  obtain ⟨U,B,_,keepB,zeroB,reverseB,diagB,clocks_eq,good⟩ :=
    exists_reflected_newton_tail_of_paid_casts oldOrder width den split range D decode γ diagPaid
      w c rfl nonzero quad E (fun _ => rfl) Uhead early
  let M := tableau A U B
  let v : Fin old ⊕ (Fin f ⊕ Fin a) → K := Sum.elim 0 w
  have component (i : Fin f ⊕ Fin a) : clocks M (Sum.inr i) = c i := congrFun clocks_eq i
  have actual : TwoOrderMomentTail.read v (clocks M) p 1 = TwoOrderMomentTail.read w c p 1 := by
    simp [TwoOrderMomentTail.read,row,dotProduct,Fintype.sum_sum_type,v,component]
  have fail : ¬HasOrder (p+1) M v := by
    apply not_hasOrder_succ_of_paidMomentDefect
    rwa [actual]
  let e := protectedChronologicalEquiv old f a
  have hFresh (i j : Fin f) (h : i<j) : M (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = 0 := by
    change B (Sum.inl i) (Sum.inl j) = 0
    rw [keepB]
    simp [E,Matrix.smul_apply,Matrix.one_apply_ne (ne_of_lt h)]
  have literal (i : Fin old ⊕ (Fin f ⊕ Fin a)) : M i i = γ := by
    rcases i with (i | i)
    · exact oldDiag i
    · exact diagB i
  obtain ⟨lower,diag,order⟩ :=
    protectedFolded_chronological M v γ (fun i j h => oldLower h) (fun _ _ => rfl)
      hFresh zeroB reverseB literal
  exact ⟨shifted e M,v ∘ e.symm,lower,diag,(order _).2 good,fun h => fail ((order _).1 h)⟩

/-- A chronological reflected extension with exact ordinary order p,
using a paid old Hilbert seed and the chosen-clock quadrature on a box.
The p! guard suffices. The same statement supplies a donor-free odd
bootstrap step and an even terminal lift from the preceding odd order. -/
theorem exists_paidExactReflectedFromHilbert_tight_on_box
    {K : Type*} [Field K] {old p q a f : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (hold : HasOrder (2*q+1) A b) (enough : p-2 ≤ 2*q+1) (within : 2*q+1 ≤ p)
    (width : q+a < p) (split : p ≤ 2*(q+1)+2) (range : p ≤ (q+1)+a+1)
    (size : f+a = p) (more : a<f) (paid : (p.factorial : K) ≠ 0)
    (γ : K) (diagPaid : γ ≠ 0) (oldLower : A.IsLowerTriangular) (oldDiag : ∀ i, A i i = γ)
    (box : Finset K) (wide : 3*p < box.card) :
    ∃ (A' : Matrix (Fin (old+p)) (Fin (old+p)) K) (b' : Fin (old+p) → K),
      A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧ HasOrder p A' b' ∧ ¬HasOrder (p+1) A' b' := by
  have paidOld : ((2*q+1).factorial : K) ≠ 0 := by
    obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial within
    intro dead
    apply paid
    rw [hk,Nat.cast_mul,dead,zero_mul]
  have den (m : ℕ) (hpos : 0<m) (hm : m≤p) : (m : K) ≠ 0 :=
    natCast_ne_zero_of_paid_factorial paid hpos hm
  obtain ⟨D,decode⟩ := exists_paidHilbertDecoder hold paidOld
  let pin : Fin a → K := reflectedSite γ
  have distinct : Function.Injective pin :=
    reflectedSite_injective_of_paid_casts γ diagPaid (by omega) den
  have slots : Fintype.card (Fin a ⊕ Fin f) = p := by simp [Nat.add_comm a f,size]
  have finMore : Fintype.card (Fin a) < Fintype.card (Fin f) := by simpa using more
  have finPaid : ((Fintype.card (Fin a ⊕ Fin f)).factorial : K) ≠ 0 := by simpa only [slots] using paid
  have finWide : 3*Fintype.card (Fin a ⊕ Fin f) < box.card := by simpa only [slots] using wide
  obtain ⟨x,w₀,_,_,w0,quad0,bad0⟩ :=
    exists_paid_pinned_quadrature_tight_on_box pin distinct finMore finPaid box finWide
  let c : Fin f ⊕ Fin a → K := Sum.elim x pin
  let w : Fin f ⊕ Fin a → K := w₀ ∘ Sum.swap
  have exchange (j : ℕ) : TwoOrderMomentTail.read w c j 1 =
      ∑ i : Fin a ⊕ Fin f, w₀ i * (Sum.elim pin x i)^j := by
    simp [TwoOrderMomentTail.read,row,dotProduct,Fintype.sum_sum_type,c,w,add_comm]
  have quad (j : ℕ) (hj : j<p) : TwoOrderMomentTail.read w c j 1 = 1/((j+1 : ℕ) : K) := by
    rw [exchange]
    exact quad0 j (by simpa only [slots] using hj)
  have bad : TwoOrderMomentTail.read w c p 1 ≠ 1/((p+1 : ℕ) : K) := by
    rw [exchange]
    simpa only [slots] using bad0
  have oldOrder : HasOrder (p-2) A b := fun t ht => hold t (ht.trans enough)
  have out := exists_paidExactReflectedOfDecodedWeights oldOrder width split range den
    D decode γ diagPaid oldLower oldDiag x w (fun i => w0 (Sum.inl i)) quad bad
  rw [size] at out
  exact out

/-- The previous box interface keeps its original size guard. -/
theorem exists_paidExactReflectedFromHilbert_on_box
    {K : Type*} [Field K] {old p q a f : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (hold : HasOrder (2*q+1) A b) (enough : p-2 ≤ 2*q+1) (within : 2*q+1 ≤ p)
    (width : q+a < p) (split : p ≤ 2*(q+1)+2) (range : p ≤ (q+1)+a+1)
    (size : f+a = p) (more : a<f) (paid : (p.factorial : K) ≠ 0)
    (γ : K) (diagPaid : γ ≠ 0) (oldLower : A.IsLowerTriangular) (oldDiag : ∀ i, A i i = γ)
    (box : Finset K) (wide : 3*p+1 < box.card) :
    ∃ (A' : Matrix (Fin (old+p)) (Fin (old+p)) K) (b' : Fin (old+p) → K),
      A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧ HasOrder p A' b' ∧ ¬HasOrder (p+1) A' b' :=
  exists_paidExactReflectedFromHilbert_tight_on_box hold enough within width split range size more paid
    γ diagPaid oldLower oldDiag box (by omega)

/-- A one-row exact order-one common-diagonal-one seed, with no field
size or extra denominator assumption. -/
theorem exists_diagonalOneSeed {K : Type*} [Field K] :
    ∃ (A : Matrix (Fin 1) (Fin 1) K) (b : Fin 1 → K),
      A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧ HasOrder 1 A b ∧ ¬HasOrder 2 A b := by
  let A : Matrix (Fin 1) (Fin 1) K := 1
  let b : Fin 1 → K := 1
  have lower : A.IsLowerTriangular := by
    change ∀ ⦃i j⦄, i < j → A i j = 0
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    omega
  refine ⟨A,b,lower,fun i => Matrix.one_apply_eq i,?_,?_⟩
  · intro t ht
    cases t with
    | leaf => simp [b,dotProduct,factorial,order]
    | butcherProduct t u =>
      have h := t.order.pos
      have h' := u.order.pos
      have hs : ((t ◂ u).order : ℕ) = (t.order : ℕ)+(u.order : ℕ) := rfl
      omega
  · intro next
    have h := next.hasQuadratureOrder 1 (by decide)
    change ((1+1 : ℕ) : K) * (b ⬝ᵥ (clocks A)^1) = 1 at h
    have bad : (2 : K) = 1 := by simpa [A,b,clocks,dotProduct] using h
    have impossible : (1 : K)+1=0+1 := by rw [one_add_one_eq_two,bad,zero_add]
    exact one_ne_zero (add_right_cancel impossible)

/-- Donor-free odd bootstrap at the exact square width. The same field
box can be reused on each lift since no earlier clock is prescribed.
For example n=98 supplies actual exact order 197 at width 99². -/
theorem exists_paidDiagonalOneOddBootstrap_tight_on_box {K : Type*} [Field K]
    (n : ℕ) (box : Finset K) (wide : 3*(2*n+1) < box.card)
    (paid : ((2*n+1).factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin ((n+1)^2)) (Fin ((n+1)^2)) K) (b : Fin ((n+1)^2) → K),
      A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧ HasOrder (2*n+1) A b ∧ ¬HasOrder (2*n+2) A b := by
  induction n with
  | zero => simpa using (exists_diagonalOneSeed (K:=K))
  | succ n ih =>
    have paidOld : ((2*n+1).factorial : K) ≠ 0 := by
      obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial (show 2*n+1≤2*(n+1)+1 by omega)
      intro dead
      apply paid
      rw [hj,Nat.cast_mul,dead,zero_mul]
    obtain ⟨A,b,lower,diag,hold,_⟩ := ih (by omega) paidOld
    have lift := exists_paidExactReflectedFromHilbert_tight_on_box
      (p:=2*(n+1)+1) (q:=n) (a:=n+1) (f:=n+2)
      hold (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) paid 1 one_ne_zero lower diag box wide
    have count : (n+1)^2+(2*(n+1)+1) = (n+1+1)^2 := by ring
    rw [count] at lift
    simpa only [Nat.add_assoc] using lift

/-- The previous box interface keeps its original size guard. -/
theorem exists_paidDiagonalOneOddBootstrap_on_box {K : Type*} [Field K]
    (n : ℕ) (box : Finset K) (wide : 3*(2*n+1)+1 < box.card)
    (paid : ((2*n+1).factorial : K) ≠ 0) :
    ∃ (A : Matrix (Fin ((n+1)^2)) (Fin ((n+1)^2)) K) (b : Fin ((n+1)^2) → K),
      A.IsLowerTriangular ∧ (∀ i, A i i = 1) ∧ HasOrder (2*n+1) A b ∧ ¬HasOrder (2*n+2) A b :=
  exists_paidDiagonalOneOddBootstrap_tight_on_box n box (by omega) paid

/-- An exact even terminal lift from the preceding odd order. It uses
the same reflected constructor and paid old Hilbert decoder, rather
than a second one-order Newton implementation. -/
theorem exists_paidEvenTerminalOfOdd_tight_on_box {K : Type*} [Field K] {old n : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (positive : 0<n) (hold : HasOrder (2*n-1) A b) (paid : ((2*n).factorial : K) ≠ 0)
    (γ : K) (diagPaid : γ ≠ 0) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ)
    (box : Finset K) (wide : 3*(2*n) < box.card) :
    ∃ (A' : Matrix (Fin (old+2*n)) (Fin (old+2*n)) K) (b' : Fin (old+2*n) → K),
      A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧ HasOrder (2*n) A' b' ∧ ¬HasOrder (2*n+1) A' b' := by
  have oldOrder : HasOrder (2*(n-1)+1) A b := by
    rwa [show 2*(n-1)+1=2*n-1 by omega]
  exact exists_paidExactReflectedFromHilbert_tight_on_box (p:=2*n) (q:=n-1) (a:=n-1) (f:=n+1)
    oldOrder (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) paid γ diagPaid lower diag box wide

/-- The previous box interface keeps its original size guard. -/
theorem exists_paidEvenTerminalOfOdd_on_box {K : Type*} [Field K] {old n : ℕ}
    {A : Matrix (Fin old) (Fin old) K} {b : Fin old → K}
    (positive : 0<n) (hold : HasOrder (2*n-1) A b) (paid : ((2*n).factorial : K) ≠ 0)
    (γ : K) (diagPaid : γ ≠ 0) (lower : A.IsLowerTriangular) (diag : ∀ i, A i i = γ)
    (box : Finset K) (wide : 3*(2*n)+1 < box.card) :
    ∃ (A' : Matrix (Fin (old+2*n)) (Fin (old+2*n)) K) (b' : Fin (old+2*n) → K),
      A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧ HasOrder (2*n) A' b' ∧ ¬HasOrder (2*n+1) A' b' :=
  exists_paidEvenTerminalOfOdd_tight_on_box positive hold paid γ diagPaid lower diag box (by omega)

end RKResearch.Certified.SDIRKReusableCohorts
