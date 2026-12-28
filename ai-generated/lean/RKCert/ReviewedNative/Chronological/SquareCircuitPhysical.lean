module

public import RKCert.ReviewedNative.Chronological.SquareCircuitReadout
public import RKCert.ReviewedNative.Chronological.SquareCircuitDiagonal
public import Mathlib.Data.Prod.Lex

@[expose] public section

/-! Flattening the finite moment state and transforming the companion
blocks to distinct scalar evaluation coordinates. -/
namespace RKResearch.Certified.Graded.SquareCircuit

open Matrix Polynomial
open scoped Classical Polynomial
noncomputable section
variable {K : Type*} [Field K]

abbrev Coord (W d : ℕ) := Lex (Fin W × Fin d)

def flatEquiv (W d : ℕ) :
    (Fin W → Fin d → K) ≃ₗ[K] (Coord W d → K) where
  toFun u i := u (ofLex i).1 (ofLex i).2
  invFun v t s := v (toLex (t,s))
  left_inv u := rfl
  right_inv v := by funext i; rfl
  map_add' u v := rfl
  map_smul' c u := rfl

def letterMatrix (d W : ℕ) (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K) (b : Bool) :
    Matrix (Coord W d) (Coord W d) K :=
  LinearMap.toMatrix' ((flatEquiv W d).toLinearMap.comp
    ((finiteLetter d W a q b).comp (flatEquiv W d).symm.toLinearMap))

theorem letterMatrix_mulVec (d W : ℕ) (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K)
    (b : Bool) (u : Fin W → Fin d → K) :
    (letterMatrix d W a q b).mulVec (flatEquiv W d u) =
      flatEquiv W d (finiteStep d W a q b u) := by
  rw [letterMatrix,LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

/-- All earlier coordinates of an extended state vanish if its original
finite-state column is supported in one later batch. -/
theorem extend_flat_single_before {W d : ℕ} (i : Coord W d) (t s : ℕ)
    (ht : t<(ofLex i).1.val) :
    extendState ((flatEquiv W d).symm (Pi.single i (1:K))) t s=0 := by
  unfold extendState
  split
  · rename_i htW
    split
    · rename_i hs
      change (Pi.single i (1:K) : Coord W d→K) (toLex (⟨t,htW⟩,⟨s,hs⟩))=0
      rw [Pi.single_eq_of_ne]
      intro he
      have hh := congrArg (fun j : Coord W d=>(ofLex j).1.val) he
      exact (Nat.ne_of_lt ht) hh
    · rfl
  · rfl

theorem extend_flat_single_same {W d : ℕ} (i : Coord W d) (s : ℕ)
    (hs : s<d) :
    extendState ((flatEquiv W d).symm (Pi.single i (1:K))) (ofLex i).1.val s =
      (Pi.single (ofLex i).2 (1:K) : Fin d→K) ⟨s,hs⟩ := by
  simp only [extendState,(ofLex i).1.isLt,hs, dite_true]
  change (Pi.single i (1:K) : Coord W d→K) (toLex ((ofLex i).1,⟨s,hs⟩))=_
  rw [Pi.single_apply,Pi.single_apply]
  congr 1
  apply propext
  constructor
  · intro h; exact congrArg (fun j : Coord W d => (ofLex j).2) h
  · intro h; apply ofLex.injective; simp [h]

/-- A finite-state column is obtained by acting on a single coordinate. -/
theorem letterMatrix_entry (d W : ℕ) (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K)
    (b : Bool) (i j : Coord W d) :
    letterMatrix d W a q b i j =
      (if b then advanceX d W a q (extendState ((flatEquiv W d).symm (Pi.single j 1)))
        else advanceB (extendState ((flatEquiv W d).symm (Pi.single j 1))))
        (ofLex i).1.val (ofLex i).2.val := by
  rw [letterMatrix,LinearMap.toMatrix'_apply]
  rfl

/-- Strict chronological causality of the primitive letter, even between
different coordinates in the same batch. -/
theorem primitiveMatrix_batch_strict (d W : ℕ) (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K)
    (i j : Coord W d) (h : (ofLex i).1≤(ofLex j).1) :
    letterMatrix d W a q false i j=0 := by
  rw [letterMatrix_entry]
  simp only [Bool.false_eq_true, ite_false]
  apply advanceB_strict (d:=d) (ofLex i).2.isLt
  intro t s ht hs
  exact extend_flat_single_before j t s (by omega)

/-- The clock letter is block lower triangular. -/
theorem clockMatrix_batch_lower (d W : ℕ) (a : ℕ → ℕ → K) (q : ℕ → ℕ → ℕ → K)
    (i j : Coord W d) (h : (ofLex i).1<(ofLex j).1) :
    letterMatrix d W a q true i j=0 := by
  rw [letterMatrix_entry]
  simp only [ite_true]
  rw [advanceX_companion a q (ofLex i).2.isLt]
  · split
    · exact extend_flat_single_before j _ _ h
    · unfold localFeedback
      apply Finset.sum_eq_zero
      intro s hs
      rw [extend_flat_single_before j _ _ h,mul_zero]
  · intro t s ht hs
    exact extend_flat_single_before j t s (by omega)

/-- A matrix of simultaneous evaluation vectors, one block per batch. -/
def blockEvaluation {d W : ℕ} (x : Fin W → Fin d → K) :
    Matrix (Coord W d) (Coord W d) K :=
  fun i j => if (ofLex i).1=(ofLex j).1 then (x (ofLex j).1 (ofLex j).2)^(ofLex i).2.val else 0

theorem blockEvaluation_mulVec {d W : ℕ} (x : Fin W → Fin d → K)
    (v : Coord W d→K) (t : Fin W) (s : Fin d) :
    (blockEvaluation x).mulVec v (toLex (t,s)) = ∑ j, (x t j)^s.val*v (toLex (t,j)) := by
  unfold Matrix.mulVec dotProduct
  rw [← (toLex (α:=Fin W × Fin d)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [blockEvaluation]
  rw [Finset.sum_eq_single t]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · simp

theorem blockEvaluation_unit [CharZero K] {d W : ℕ} (x : Fin W → Fin d → K)
    (distinct : ∀ t, Function.Injective (x t)) : IsUnit (blockEvaluation x).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  funext i
  let t := (ofLex i).1
  let k := (ofLex i).2
  let _ : Nonempty (Fin d) := ⟨k⟩
  let S := Finset.univ.image (x t)
  let z : K→K := fun y => (v-w) (toLex (t,Function.invFun (x t) y))
  have inv (j : Fin d) : Function.invFun (x t) (x t j)=j :=
    Function.leftInverse_invFun (distinct t) j
  have card : S.card=d := by simp [S,Finset.card_image_of_injective _ (distinct t)]
  have hg : (blockEvaluation x).mulVec (v-w)=0 := by rw [Matrix.mulVec_sub,h,sub_self]
  have hz (m : ℕ) (hm : m<S.card) : (∑ y∈S, y^m*z y)=0 := by
    unfold S
    rw [Finset.sum_image (distinct t).injOn]
    have hh := congrFun hg (toLex (t,⟨m,by omega⟩))
    rw [blockEvaluation_mulVec] at hh
    simpa [z,inv] using hh
  have he := power_moment_separate S z hz (x t k) (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)
  have he' : v (toLex (t,k))-w (toLex (t,k))=0 := by simpa [z,inv] using he
  exact sub_eq_zero.mp he'

def batch {d W : ℕ} (i : Coord W d) : (Fin W)ᵒᵈ := (ofLex i).1

def BatchStrict {d W : ℕ} (B : Matrix (Coord W d) (Coord W d) K) : Prop :=
  ∀ i j, (ofLex i).1≤(ofLex j).1 → B i j=0

theorem BatchStrict.mul_left {d W : ℕ} {B L : Matrix (Coord W d) (Coord W d) K}
    (hB : BatchStrict B) (hL : L.BlockTriangular batch) :
    BatchStrict (L*B) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : (ofLex k).1≤(ofLex j).1
  · rw [hB k j hk,mul_zero]
  · have hi : (ofLex i).1<(ofLex k).1 := h.trans_lt (lt_of_not_ge hk)
    rw [hL (show batch k<batch i from hi),zero_mul]

theorem BatchStrict.mul_right {d W : ℕ} {B L : Matrix (Coord W d) (Coord W d) K}
    (hB : BatchStrict B) (hL : L.BlockTriangular batch) :
    BatchStrict (B*L) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : (ofLex i).1≤(ofLex k).1
  · rw [hB i k hk,zero_mul]
  · have hj : (ofLex k).1<(ofLex j).1 := (lt_of_not_ge hk).trans_le h
    rw [hL (show batch j<batch k from hj),mul_zero]

theorem BatchStrict.scalar_strict {d W : ℕ} {B : Matrix (Coord W d) (Coord W d) K}
    (hB : BatchStrict B) : ∀ i j, i≤j → B i j=0 := by
  intro i j h
  apply hB
  rcases h.lt_or_eq with h|rfl
  · rcases Prod.Lex.lt_iff.mp h with h|⟨h,_⟩
    · exact h.le
    · exact h.le
  · exact le_rfl

theorem blockEvaluation_lower {d W : ℕ} (x : Fin W→Fin d→K) :
    (blockEvaluation x).BlockTriangular batch := by
  intro i j h
  simp [blockEvaluation,ne_of_lt (show (ofLex i).1<(ofLex j).1 from h)]

theorem blockEvaluation_inv_lower [CharZero K] {d W : ℕ} (x : Fin W→Fin d→K)
    (distinct : ∀ t, Function.Injective (x t)) :
    (blockEvaluation x)⁻¹.BlockTriangular batch := by
  let _ := (blockEvaluation x).invertibleOfIsUnitDet (blockEvaluation_unit x distinct)
  exact blockTriangular_inv_of_blockTriangular (blockEvaluation_lower x)

def evaluationColumn {d W : ℕ} (x : Fin W→Fin d→K) (j : Coord W d) :
    Fin W→Fin d→K := (flatEquiv W d).symm (fun i=>blockEvaluation x i j)

theorem extend_eval_before {d W : ℕ} (x : Fin W→Fin d→K) (j : Coord W d)
    (t s : ℕ) (ht : t<(ofLex j).1.val) :
    extendState (evaluationColumn x j) t s=0 := by
  unfold extendState
  split
  · rename_i htW
    split
    · rename_i hs
      change blockEvaluation x (toLex (⟨t,htW⟩,⟨s,hs⟩)) j=0
      simp [blockEvaluation,show (⟨t,htW⟩:Fin W) ≠ (ofLex j).1 from
        ne_of_lt (show (⟨t,htW⟩:Fin W)<(ofLex j).1 from ht)]
    · rfl
  · rfl

theorem extend_eval_same {d W : ℕ} (x : Fin W→Fin d→K) (j : Coord W d)
    (s : ℕ) (hs : s<d) :
    extendState (evaluationColumn x j) (ofLex j).1.val s =
      (x (ofLex j).1 (ofLex j).2)^s := by
  simp only [extendState,(ofLex j).1.isLt,hs,dite_true]
  change blockEvaluation x (toLex ((ofLex j).1,⟨s,hs⟩)) j=_
  simp [blockEvaluation]

def clocks {d W : ℕ} (x : Fin W→Fin d→K) (i : Coord W d) : K :=
  x (ofLex i).1 (ofLex i).2

/-- Applying the clock to an evaluation column agrees on its first
occupied batch with multiplication by its eigenvalue. The residual
is strictly later in batch order. -/
theorem clock_eval_residual {d W : ℕ} (a : ℕ→ℕ→K) (q : ℕ→ℕ→ℕ→K)
    (x : Fin W→Fin d→K)
    (root : ∀ t j, (x t j)^d=∑ s∈Finset.range d, a t.val s*(x t j)^s) :
    BatchStrict (letterMatrix d W a q true*blockEvaluation x-
      blockEvaluation x*diagonal (clocks x)) := by
  intro i j hij
  rw [Matrix.sub_apply,Matrix.mul_diagonal]
  apply sub_eq_zero.mpr
  let u := evaluationColumn x j
  have hv := congrFun (letterMatrix_mulVec d W a q true u) i
  change (letterMatrix d W a q true*blockEvaluation x) i j =
    restrictState d W (advanceX d W a q (extendState u)) (ofLex i).1 (ofLex i).2 at hv
  rw [hv]
  rcases hij.lt_or_eq with hlt|he
  · rw [restrictState,advanceX_companion a q (ofLex i).2.isLt]
    · have hz : blockEvaluation x i j=0 := by simp [blockEvaluation,ne_of_lt hlt]
      rw [hz,zero_mul]
      split
      · exact extend_eval_before x j _ _ hlt
      · unfold localFeedback
        apply Finset.sum_eq_zero
        intro s _
        rw [extend_eval_before x j _ _ hlt,mul_zero]
    · intro t s ht hs
      exact extend_eval_before x j t s (by omega)
  · rw [restrictState]
    have hbefore : ∀ t s, t<(ofLex i).1.val → s<d → extendState u t s=0 :=
      fun t s ht _ => extend_eval_before x j t s (by omega)
    have hrow (s : ℕ) (hs : s<d) :
        extendState u (ofLex i).1.val s=(clocks x j)^s := by
      change extendState (evaluationColumn x j) (ofLex i).1.val s=_
      rw [he,extend_eval_same x j s hs]
      rfl
    have hroot : (clocks x j)^d=∑ s∈Finset.range d, a (ofLex i).1.val s*(clocks x j)^s := by
      rw [he]
      exact root (ofLex j).1 (ofLex j).2
    rw [companion_eigen a q (clocks x j) (ofLex i).2.isLt hbefore hrow hroot,
      hrow _ (ofLex i).2.isLt]
    simp [blockEvaluation,he,clocks,mul_comm]

/-- Both transformed letters have the required scalar triangular
shape, and the transformed clock has the prescribed diagonal. -/
theorem evaluation_transform [CharZero K] {d W : ℕ}
    (a : ℕ→ℕ→K) (q : ℕ→ℕ→ℕ→K) (x : Fin W→Fin d→K)
    (distinct : ∀ t, Function.Injective (x t))
    (root : ∀ t j, (x t j)^d=∑ s∈Finset.range d, a t.val s*(x t j)^s) :
    let V := blockEvaluation x
    let X' := V⁻¹*letterMatrix d W a q true*V
    let B' := V⁻¹*letterMatrix d W a q false*V
    X'.IsLowerTriangular ∧ X'.diag=clocks x ∧ (∀ i j, i≤j→B' i j=0) := by
  let V := blockEvaluation x
  let X := letterMatrix d W a q true
  let B := letterMatrix d W a q false
  let R := X*V-V*diagonal (clocks x)
  have hu := blockEvaluation_unit x distinct
  have hl := blockEvaluation_lower x
  have hi := blockEvaluation_inv_lower x distinct
  have hr := clock_eval_residual a q x root
  have hconj : V⁻¹*X*V=diagonal (clocks x)+V⁻¹*R := by
    unfold R
    rw [mul_sub,←mul_assoc,←mul_assoc,show V⁻¹*V=1 from nonsing_inv_mul V hu,one_mul]
    abel
  have hr' := (hr.mul_left hi).scalar_strict
  refine ⟨?_,?_,?_⟩
  · change (V⁻¹*X*V).IsLowerTriangular
    rw [hconj]
    intro i j hij
    change i<j at hij
    rw [Matrix.add_apply,Matrix.diagonal_apply_ne _ (ne_of_lt hij),hr' i j hij.le,add_zero]
  · change (V⁻¹*X*V).diag=clocks x
    rw [hconj]
    ext i
    change (diagonal (clocks x)) i i + (V⁻¹*R) i i=clocks x i
    rw [Matrix.diagonal_apply_eq, hr' i i le_rfl, add_zero]
  · have hb : BatchStrict B := primitiveMatrix_batch_strict d W a q
    exact ((hb.mul_left hi).mul_right hl).scalar_strict

/-- Simultaneously change the evaluation and scalar eigenframes.
Only the global distinctness of the roots is needed; all remaining
algebra is independent of the site field. -/
theorem physical_letters [CharZero K] {d W : ℕ}
    (a : ℕ→ℕ→K) (q : ℕ→ℕ→ℕ→K) (x : Fin W→Fin d→K)
    (distinct : Function.Injective (clocks x))
    (root : ∀ t j, (x t j)^d=∑ s∈Finset.range d, a t.val s*(x t j)^s) :
    ∃ P : Matrix (Coord W d) (Coord W d) K, IsUnit P.det ∧
      P⁻¹*letterMatrix d W a q true*P=diagonal (clocks x) ∧
      ∀ i j, i≤j→(P⁻¹*letterMatrix d W a q false*P) i j=0 := by
  let V := blockEvaluation x
  let X := letterMatrix d W a q true
  let B := letterMatrix d W a q false
  have per (t : Fin W) : Function.Injective (x t) := by
    intro i j h
    have h' : clocks x (toLex (t,i))=clocks x (toLex (t,j)) := h
    exact congrArg (fun k : Coord W d=>(ofLex k).2) (distinct h')
  have hu : IsUnit V.det := blockEvaluation_unit x per
  obtain ⟨hX,hdiag,hB⟩:=evaluation_transform a q x per root
  have hd : Function.Injective (fun i=>(V⁻¹*X*V) i i) := by
    change Function.Injective ((V⁻¹*X*V).diag)
    rw [hdiag]
    exact distinct
  obtain ⟨Q,hQ,_,_,hQX,hQB⟩:=causal_diagonalize (V⁻¹*X*V) (V⁻¹*B*V) hX hB hd
  refine ⟨V*Q,?_ ,?_,?_⟩
  · rw [Matrix.det_mul]
    exact hu.mul hQ
  · rw [Matrix.mul_inv_rev, hdiag] at *
    -- the inverse product is in the reversed order
    simpa only [Matrix.mul_assoc] using hQX
  · intro i j hij
    have h := hQB i j hij
    rw [Matrix.mul_inv_rev]
    simpa only [Matrix.mul_assoc] using h

/-- The state word in matrix coordinates. -/
def matrixWord {ι : Type*} [Fintype ι] (X B : Matrix ι ι K) :
    List Bool → (ι→K) → ι→K
  | [],v => v
  | b::bs,v => matrixWord X B bs ((if b then X else B).mulVec v)

theorem matrixWord_flat {d W : ℕ} (a : ℕ→ℕ→K) (q : ℕ→ℕ→ℕ→K)
    (bs : List Bool) (u : Fin W→Fin d→K) :
    matrixWord (letterMatrix d W a q true) (letterMatrix d W a q false)
      bs (flatEquiv W d u)=flatEquiv W d (finiteWord d W a q bs u) := by
  induction bs generalizing u with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simpa only [matrixWord,finiteWord,Bool.false_eq_true,ite_false,
        letterMatrix_mulVec] using ih (finiteStep d W a q false u)
    · simpa only [matrixWord,finiteWord,ite_true,
        letterMatrix_mulVec] using ih (finiteStep d W a q true u)

theorem matrixWord_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P X B : Matrix ι ι K) (hu : IsUnit P.det) (bs : List Bool) (v : ι→K) :
    P.mulVec (matrixWord (P⁻¹*X*P) (P⁻¹*B*P) bs v) =
      matrixWord X B bs (P.mulVec v) := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [matrixWord,Bool.false_eq_true,ite_false]
      rw [ih,Matrix.mulVec_mulVec,←mul_assoc,←mul_assoc,Matrix.mul_nonsing_inv _ hu,one_mul,
        ←Matrix.mulVec_mulVec]
    · simp only [matrixWord,ite_true]
      rw [ih,Matrix.mulVec_mulVec,←mul_assoc,←mul_assoc,Matrix.mul_nonsing_inv _ hu,one_mul,
        ←Matrix.mulVec_mulVec]

/-- A physical circuit with a diagonal clock and strictly lower
triangular primitive matrix, assuming fully split distinct companion
roots. The input/output are fixed scalar linear maps. -/
theorem exists_physical_square_circuit_of_ker [CharZero K] {d W N L n : ℕ}
    (phi : K[X] →ₗ[K] K)
    (a : ℕ→ℕ→K) (q : ℕ→ℕ→ℕ→K)
    (rec : Recovery d L phi a q) (budget : N+W≤L+d+1)
    (hker : (terminalRead d W n (N+n) phi).ker=⊥)
    (x : Fin W→Fin d→K) (distinct : Function.Injective (clocks x))
    (root : ∀ t j, (x t j)^d=∑ s∈Finset.range d, a t.val s*(x t j)^s) :
    ∃ B : Matrix (Coord W d) (Coord W d) K, (∀ i j, i≤j→B i j=0) ∧
      ∃ E : K[X] →ₗ[K] (Coord W d→K), ∃ D : (Coord W d→K) →ₗ[K] K[X],
        ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length≤n →
          D (matrixWord (diagonal (clocks x)) B bs (E G)) =
            modelWord primitive (fun P=>Polynomial.X*P) bs G := by
  obtain ⟨D,hD⟩:=exists_square_state_circuit_of_ker phi a q rec budget hker
  obtain ⟨P,hu,hX,hB⟩:=physical_letters a q x distinct root
  let X := letterMatrix d W a q true
  let B := letterMatrix d W a q false
  refine ⟨P⁻¹*B*P,hB, (P⁻¹).mulVecLin.comp
    ((flatEquiv W d).toLinearMap.comp (inputMap d W phi)),
    D.comp ((flatEquiv W d).symm.toLinearMap.comp P.mulVecLin),?_⟩
  intro G hg bs hn
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,Matrix.mulVecLin_apply]
  rw [←hX, matrixWord_conj P X B hu, Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu]
  simp only [Matrix.one_mulVec]
  rw [matrixWord_flat,LinearEquiv.symm_apply_apply]
  exact hD G hg bs hn

theorem exists_physical_square_circuit [CharZero K] {d W N L n : ℕ}
    (S : Finset K) (hcard : S.card=d)
    (a : ℕ→ℕ→K) (q : ℕ→ℕ→ℕ→K)
    (rec : Recovery d L (sumJet d S) a q) (budget : N+W≤L+d+1)
    (window : W=n+2*d) (degree : N+n≤d*(d+1))
    (x : Fin W→Fin d→K) (distinct : Function.Injective (clocks x))
    (root : ∀ t j, (x t j)^d=∑ s∈Finset.range d, a t.val s*(x t j)^s) :
    ∃ B : Matrix (Coord W d) (Coord W d) K, (∀ i j, i≤j→B i j=0) ∧
      ∃ E : K[X] →ₗ[K] (Coord W d→K), ∃ D : (Coord W d→K) →ₗ[K] K[X],
        ∀ G : K[X], G.natDegree<N → ∀ bs : List Bool, bs.length≤n →
          D (matrixWord (diagonal (clocks x)) B bs (E G)) =
            modelWord primitive (fun P=>Polynomial.X*P) bs G :=
  exists_physical_square_circuit_of_ker (sumJet d S) a q rec budget
    (terminalRead_ker S hcard window degree) x distinct root

end
end RKResearch.Certified.Graded.SquareCircuit
