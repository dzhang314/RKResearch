module
public import RKCert.ReviewedNative.Chronological.DenseStageProgram
public import RKCert.ReviewedNative.Chronological.SquareCircuitReal
public import RKResearch.ERK
@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift

open Polynomial RKResearch FiniteRootedTree Matrix Finset SquareCircuit
open scoped Polynomial FiniteRootedTree Matrix
noncomputable section
variable {K : Type*} [Field K]
variable {I J : Type*} [Fintype I] [Fintype J]

theorem pull_mulVec (e : J≃I) (A : Matrix I I K) (v : I→K) :
    (A.submatrix e e).mulVec (v∘e)=(A.mulVec v)∘e := by
  have back : (v∘e)∘e.symm=v := by funext i; simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rw [Matrix.submatrix_mulVec_equiv,back]

theorem pull_matrixWord (e : J≃I) (X B : Matrix I I K) (bs : List Bool) (v : I→K) :
    matrixWord (X.submatrix e e) (B.submatrix e e) bs (v∘e)=
      (matrixWord X B bs v)∘e := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [matrixWord,Bool.false_eq_true,ite_false,ite_true,pull_mulVec,ih]

theorem pull_diagonal [DecidableEq I] [DecidableEq J] (e : J≃I) (clock : I→K) :
    (diagonal clock).submatrix e e=diagonal (clock∘e) := by
  ext i j
  by_cases h : i=j
  · subst j; simp
  · have h' : e i≠e j := fun he=>h (e.injective he)
    simp [Matrix.submatrix,Matrix.diagonal,h,h']

theorem pull_weight (e : J≃I) (A : Matrix I I K) (t : FiniteRootedTree) :
    Φ t (A.submatrix e e)=Φ t A∘e := by
  induction t with
  | leaf => rfl
  | butcherProduct t u ht hu =>
    simp only [Φ,ht,hu,pull_mulVec]
    rfl

theorem pull_denseOrder (e : J≃I) (A : Matrix I I K) (b : I→K[X]) (k : ℕ)
    (h : DenseOrder k A b) : DenseOrder k (A.submatrix e e) (b∘e) := by
  intro t ht
  rw [pull_weight]
  rw [Fintype.sum_equiv e (fun i=> (Φ t A∘e) i • (b∘e) i) (fun i=>Φ t A i • b i) (by intro i; rfl)]
  exact h t ht

/-- A lexicographic physical site has the usual row-major index. -/
def coordFin (W d : ℕ) : Coord W d ≃ Fin (W*d) := finProdFinEquiv

theorem coordFin_strictMono (W d : ℕ) : StrictMono (coordFin W d) := by
  intro x y h
  have hxy := Prod.Lex.lt_iff.mp h
  change (ofLex x).2.val+d*(ofLex x).1.val < (ofLex y).2.val+d*(ofLex y).1.val
  rcases hxy with hxy|⟨he,hxy⟩
  · have h1 : (ofLex x).1.val+1≤(ofLex y).1.val := hxy
    have h2 := Nat.mul_le_mul_left d h1
    rw [Nat.mul_add,mul_one] at h2
    have h3 := (ofLex x).2.isLt
    omega
  · have hv : (ofLex x).1.val=(ofLex y).1.val := congrArg Fin.val he
    have hlt : (ofLex x).2.val<(ofLex y).2.val := hxy
    rw [hv]
    omega

/-- The sole field-specific input to the dense and reflected constructions. -/
def FinCircuitProvider (F : Type*) [Field F] : Prop :=
  ∀ (N w d : ℕ), 0<w → 2≤d → 2∣d → N+w+d≤d*d+2 →
    let q := (w+2*d-1)*d
    ∃ clock : Fin q→F, ∃ B : Matrix (Fin q) (Fin q) F, ERK B ∧
      ∃ E : F[X] →ₗ[F] (Fin q→F), ∃ D : (Fin q→F) →ₗ[F] F[X],
        ∀ G : F[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
          D (matrixWord (diagonal clock) B bs (E G))=modelWord primitive (fun P=>X*P) bs G

theorem exists_fin_circuit_ivt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ivt : PolynomialIVT F) (N w d : ℕ) (hw : 0<w) (hd : 2≤d) (heven : 2∣d)
    (budget : N+w+d≤d*d+2) :
    let q := (w+2*d-1)*d
    ∃ clock : Fin q→F, ∃ B : Matrix (Fin q) (Fin q) F, ERK B ∧
      ∃ E : F[X] →ₗ[F] (Fin q→F), ∃ D : (Fin q→F) →ₗ[F] F[X],
        ∀ G : F[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
          D (matrixWord (diagonal clock) B bs (E G))=modelWord primitive (fun P=>X*P) bs G := by
  have hb : N+(w+2*d-1)≤d*d+d+1 := by omega
  have hwindow : w+2*d-1=w-1+2*d := by omega
  have hdegree : N+(w-1)≤d*(d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  obtain ⟨x,hx,hx0,B,hB,E,D,h⟩ := exists_square_circuit_ivt (K:=F) ivt (d:=d) (W:=w+2*d-1)
    (N:=N) (n:=w-1) (by omega) heven hb hwindow hdegree
  let e := (coordFin (w+2*d-1) d).symm
  let L := LinearEquiv.funCongrLeft F F e
  refine ⟨x∘e,B.submatrix e e,?_,L.toLinearMap.comp E,D.comp L.symm.toLinearMap,?_⟩
  · intro i j hij
    apply hB
    by_contra hn
    have hh := coordFin_strictMono (w+2*d-1) d (lt_of_not_ge hn)
    have hhh : j < i := by simpa only [e,Equiv.apply_symm_apply] using hh
    exact (not_lt_of_ge hij) hhh
  · intro G hG bs hbs
    change D (L.symm (matrixWord (diagonal (x∘e)) (B.submatrix e e) bs (E G∘e)))=_
    rw [← pull_diagonal,pull_matrixWord]
    have he (v : Coord (w+2*d-1) d→F) : L.symm (v∘e)=v := by
      funext i
      simp [L,LinearEquiv.funCongrLeft]
    rw [he]
    exact h G hG bs (by omega)

theorem exists_fin_real_circuit (N w d : ℕ) (hw : 0<w) (hd : 2≤d) (heven : 2∣d)
    (budget : N+w+d≤d*d+2) :
    let q := (w+2*d-1)*d
    ∃ clock : Fin q→ℝ, ∃ B : Matrix (Fin q) (Fin q) ℝ, ERK B ∧
      ∃ E : ℝ[X] →ₗ[ℝ] (Fin q→ℝ), ∃ D : (Fin q→ℝ) →ₗ[ℝ] ℝ[X],
        ∀ G : ℝ[X], G.natDegree<N → ∀ bs : List Bool, bs.length<w →
          D (matrixWord (diagonal clock) B bs (E G))=modelWord primitive (fun P=>X*P) bs G := exists_fin_circuit_ivt real_polynomialIVT N w d hw hd heven budget

/-- Flatten the two chronological append operations to ordinary Fin stages. -/
def denseFinEquiv (s m q : ℕ) : ((Fin s⊕Fin m)⊕Fin q) ≃ Fin (s+m+q) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

theorem denseAppend_erk {s m q : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (hA : ERK A) (b : Fin s→K[X]) (x : Fin m→K) (clock : Fin q→K)
    (E : K[X] →ₗ[K] (Fin q→K)) (B : Matrix (Fin q) (Fin q) K) (hB : ERK B) :
    ERK ((denseAppendMatrix A b x clock E B).submatrix (denseFinEquiv s m q).symm (denseFinEquiv s m q).symm) := by
  intro i j hij
  obtain ⟨i,rfl⟩ := (denseFinEquiv s m q).surjective i
  obtain ⟨j,rfl⟩ := (denseFinEquiv s m q).surjective j
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  cases i with
  | inl i =>
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        cases j with
        | inl j =>
          apply hA
          change i.val≤j.val at hij
          exact hij
        | inr j => rfl
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        cases j with
        | inl j =>
          change s+i.val≤j.val at hij
          omega
        | inr j => rfl
      | inr j => rfl
  | inr i =>
    cases j with
    | inl j =>
      cases j with
      | inl j =>
        change s+m+i.val≤j.val at hij
        omega
      | inr j =>
        change s+m+i.val≤s+j.val at hij
        omega
    | inr j =>
      apply hB
      change s+m+i.val≤s+m+j.val at hij
      change i.val≤j.val
      omega

/-- A certified dense method with explicit chronological stages and
degree-bounded, time-origin-zero output weight polynomials. -/
def ValidDense (k : ℕ) {s : ℕ} (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K[X]) : Prop :=
  ERK A ∧ DenseOrder k A b ∧ (∀ i, (b i).natDegree≤k) ∧ ∀ i, (b i).eval 0=0

theorem validDense_zero : ValidDense (K:=K) 0 (0 : Matrix (Fin 0) (Fin 0) K) 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; exact Fin.elim0 i
  · intro t ht; have := t.order.pos; omega
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

theorem validDense_append [CharZero K] {s k m q : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (b : Fin s→K[X]) (h : ValidDense k A b) (hk : k+1≤m) (hcut : m≤2*k+2)
    (clock : Fin q→K) (B : Matrix (Fin q) (Fin q) K) (hB : ERK B)
    (E : K[X] →ₗ[K] (Fin q→K)) (D : (Fin q→K) →ₗ[K] K[X])
    (circuit : ∀ G : K[X], G.natDegree<m+1 → ∀ bs : List Bool, bs.length<m-(k+1) →
      D (matrixWord (diagonal clock) B bs (E G)) = modelWord primitive (fun P=>X*P) bs G) :
    ∃ A' : Matrix (Fin (s+m+q)) (Fin (s+m+q)) K, ∃ b', ValidDense m A' b' := by
  let x : Fin m→K := fun i=>i.val
  have hx : Function.Injective x := by
    intro i j h
    apply Fin.ext
    exact Nat.cast_injective h
  let e := (denseFinEquiv s m q).symm
  let A' := denseAppendMatrix A b x clock E B
  let b' : ((Fin s⊕Fin m)⊕Fin q)→K[X] := denseAppendWeights x clock D
  refine ⟨A'.submatrix e e,b'∘e,?_,?_,?_,?_⟩
  · exact denseAppend_erk A h.1 b x clock E B hB
  · exact pull_denseOrder e A' b' m (denseAppend_order A b k hk hcut h.2.1 h.2.2.1
      h.2.2.2 x hx clock E B (fun _ _ hij=>hB hij) D circuit)
  · intro i; exact denseAppendWeights_degree x clock D (e i)
  · intro i; exact denseAppendWeights_zero x clock D (e i)

/-- A one-order dense lift needs only the interpolation block. -/
theorem validDense_step [CharZero K] {s k : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (b : Fin s→K[X]) (h : ValidDense k A b) :
    ∃ A' : Matrix (Fin (s+(k+1))) (Fin (s+(k+1))) K, ∃ b', ValidDense (k+1) A' b' := by
  have hB : ERK (0 : Matrix (Fin 0) (Fin 0) K) := by intro i; exact Fin.elim0 i
  obtain ⟨A',b',hh⟩ := validDense_append A b h (m:=k+1) (q:=0) (by omega) (by omega)
    0 0 hB 0 0 (by intro G hG bs hb; omega)
  exact ⟨A',b',hh⟩

/-- Dense lift over any supplied local circuit provider, with a certified finite stage budget; no
asymptotic estimate is assumed. -/
theorem validDense_square_lift_of_provider {F : Type*} [Field F] [CharZero F]
    (provider : FinCircuitProvider F) {s k m d : ℕ} (A : Matrix (Fin s) (Fin s) F)
    (b : Fin s→F[X]) (h : ValidDense k A b) (hk : k+2≤m) (hcut : m≤2*k+2)
    (hd : 2≤d) (heven : 2∣d) (budget : m+1+(m-(k+1))+d≤d*d+2) :
    let q := (m-(k+1)+2*d-1)*d
    ∃ A' : Matrix (Fin (s+m+q)) (Fin (s+m+q)) F, ∃ b', ValidDense m A' b' := by
  obtain ⟨clock,B,hB,E,D,hc⟩ := provider (m+1) (m-(k+1)) d (by omega) hd heven budget
  exact validDense_append A b h (by omega) hcut clock B hB E D hc

theorem validDense_square_lift_ivt {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (ivt : PolynomialIVT F) {s k m d : ℕ} (A : Matrix (Fin s) (Fin s) F)
    (b : Fin s→F[X]) (h : ValidDense k A b) (hk : k+2≤m) (hcut : m≤2*k+2)
    (hd : 2≤d) (heven : 2∣d) (budget : m+1+(m-(k+1))+d≤d*d+2) :
    let q := (m-(k+1)+2*d-1)*d
    ∃ A' : Matrix (Fin (s+m+q)) (Fin (s+m+q)) F, ∃ b', ValidDense m A' b' :=
  validDense_square_lift_of_provider (exists_fin_circuit_ivt ivt) A b h hk hcut hd heven budget

theorem validDense_square_lift {s k m d : ℕ} (A : Matrix (Fin s) (Fin s) ℝ)
    (b : Fin s→ℝ[X]) (h : ValidDense k A b) (hk : k+2≤m) (hcut : m≤2*k+2)
    (hd : 2≤d) (heven : 2∣d) (budget : m+1+(m-(k+1))+d≤d*d+2) :
    let q := (m-(k+1)+2*d-1)*d
    ∃ A' : Matrix (Fin (s+m+q)) (Fin (s+m+q)) ℝ, ∃ b', ValidDense m A' b' :=
  validDense_square_lift_ivt real_polynomialIVT A b h hk hcut hd heven budget


end
end RKResearch.Certified.Graded.DenseLift
