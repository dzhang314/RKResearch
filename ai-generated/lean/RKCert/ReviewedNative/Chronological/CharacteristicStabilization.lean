module
public import RKResearch.ERK
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section
namespace RKResearch.Certified.Graded.AlgebraicTransfer

open FirstOrder FirstOrder.Language FirstOrder.Ring
open scoped FirstOrder Matrix
noncomputable section
universe u

/-- A finite integer-polynomial system written as an existential sentence. -/
def zeroSentence {ι : Type*} [Finite ι] (S : Finset (FreeCommRing ι)) :
    Language.ring.Sentence :=
  Formula.iExs ι (Formula.iInf fun P : S =>
    ((termOfFreeCommRing P.val).relabel Sum.inr).equal 0)

theorem realize_zeroSentence {ι K : Type*} [Finite ι] [CommRing K]
    [CompatibleRing K] (S : Finset (FreeCommRing ι)) :
    K ⊨ zeroSentence S ↔ ∃ x : ι→K, ∀ P ∈ S, FreeCommRing.lift x P=0 := by
  unfold zeroSentence Sentence.Realize
  rw [Formula.realize_iExs]
  simp only [Formula.realize_iInf, Formula.realize_equal, Term.realize_relabel,
    Sum.elim_comp_inr, realize_termOfFreeCommRing, realize_zero, Subtype.forall]

/-- A possibly infinite set of polynomial identities in finitely many
variables has an equivalent finite set, uniformly over all rings. -/
theorem exists_finite_zeroSystem {ι : Type*} [Finite ι]
    (S : Set (FreeCommRing ι)) :
    ∃ T : Finset (FreeCommRing ι), ∀ (K : Type*) [CommRing K] (x : ι→K),
      (∀ P∈T, FreeCommRing.lift x P=0) ↔ (∀ P∈S, FreeCommRing.lift x P=0) := by
  let : IsNoetherianRing (FreeCommRing ι) :=
    isNoetherianRing_of_ringEquiv _ (freeCommRingEquivMvPolynomialInt ι).symm
  obtain ⟨T,hT⟩ := (IsNoetherian.noetherian (Ideal.span S))
  refine ⟨T,fun K _ x=>?_⟩
  have h (U : Set (FreeCommRing ι)) :
      (∀ P∈U, FreeCommRing.lift x P=0) ↔ Ideal.span U≤RingHom.ker (FreeCommRing.lift x) := by
    rw [Ideal.span_le]
    rfl
  change (∀ P∈(↑T : Set (FreeCommRing ι)), FreeCommRing.lift x P=0) ↔ _
  rw [h, h]
  exact iff_of_eq (congrArg (fun J : Ideal (FreeCommRing ι)=> J≤RingHom.ker (FreeCommRing.lift x)) hT)

/-- The truth value of a fixed sentence in ACF stabilizes outside a
finite set of prime characteristics. Both truth and falsity transfer. -/
theorem sentence_stabilization (φ : Language.ring.Sentence) :
    ∃ E : Finset Nat.Primes, ∀ q : Nat.Primes, q∉E →
      ((Theory.ACF q ⊨ᵇ φ) ↔ (Theory.ACF 0 ⊨ᵇ φ)) := by
  by_cases h : Theory.ACF 0 ⊨ᵇ φ
  · have hf := FirstOrder.Field.finite_ACF_prime_not_realize_of_ACF_zero_realize φ h
    refine ⟨hf.toFinset,fun q hq=>iff_of_true ?_ h⟩
    by_contra hn
    exact hq (hf.mem_toFinset.mpr hn)
  · have hn := (FirstOrder.Field.ACF_isComplete (Or.inr rfl)).models_not_iff φ |>.mpr h
    have hf := FirstOrder.Field.finite_ACF_prime_not_realize_of_ACF_zero_realize φ.not hn
    refine ⟨hf.toFinset,fun q hq=>iff_of_false ?_ h⟩
    intro hp
    have hnq : ¬Theory.ACF q ⊨ᵇ φ.not := fun hnq=>
      ((FirstOrder.Field.ACF_isComplete (Or.inl q.property)).models_not_iff φ).mp hnq hp
    exact hq (hf.mem_toFinset.mpr hnq)

/-- Any integer-polynomial feasibility problem in a finite list of variables
has the same truth value in characteristic zero and in all sufficiently large
algebraically closed prime characteristics. -/
theorem polynomial_stabilization {ι : Type*} {L : Type u} [Finite ι] [Field L] [CharZero L]
    [IsAlgClosed L] (S : Set (FreeCommRing ι)) :
    ∃ E : Finset Nat.Primes, ∀ q : Nat.Primes, q∉E →
      ∀ (K : Type u) [Field K] [CharP K q] [IsAlgClosed K],
        (∃ x : ι→K, ∀ P∈S, FreeCommRing.lift x P=0) ↔
        (∃ x : ι→L, ∀ P∈S, FreeCommRing.lift x P=0) := by
  obtain ⟨T,hT⟩ := exists_finite_zeroSystem S
  obtain ⟨E,hE⟩ := sentence_stabilization (zeroSentence T)
  refine ⟨E,fun q hq K _ _ _=>?_⟩
  let _ := compatibleRingOfRing K
  let _ := compatibleRingOfRing L
  rw [← exists_congr (hT K), ← exists_congr (hT L), ← realize_zeroSentence, ← realize_zeroSentence]
  rw [(FirstOrder.Field.ACF_isComplete (Or.inl q.property)).realize_sentence_iff,
      (FirstOrder.Field.ACF_isComplete (Or.inr rfl)).realize_sentence_iff]
  exact hE q hq

/-- Cleared tree equations for an arbitrary polynomial parametrization of
a tableau. Extra shape and reciprocal equations can be adjoined separately. -/
def orderEquations {ι : Type*} {s : ℕ} (p : ℕ)
    (A : Matrix (Fin s) (Fin s) (FreeCommRing ι)) (b : Fin s→FreeCommRing ι) :
    Set (FreeCommRing ι) :=
  {P | ∃ t : FiniteRootedTree, t.order≤p ∧
    P=(t.factorial : FreeCommRing ι)*(b ⬝ᵥ Φ t A)-1}

theorem orderEquations_iff {ι K : Type*} [CommRing K] {s p : ℕ}
    (A : Matrix (Fin s) (Fin s) (FreeCommRing ι)) (b : Fin s→FreeCommRing ι)
    (x : ι→K) :
    (∀ P∈orderEquations p A b, FreeCommRing.lift x P=0) ↔
    HasOrder p (A.map (FreeCommRing.lift x)) (FreeCommRing.lift x ∘ b) := by
  constructor
  · intro h t ht
    have h' := h _ (show _∈orderEquations p A b from ⟨t,ht,rfl⟩)
    simpa only [map_sub,map_mul,map_natCast,RingHom.map_dotProduct,map_Φ,map_one,
      sub_eq_zero] using h'
  · intro h P hP
    obtain ⟨t,ht,rfl⟩ := hP
    simpa only [map_sub,map_mul,map_natCast,RingHom.map_dotProduct,map_Φ,map_one,
      sub_eq_zero] using h t ht

/-- Every fixed polynomial tableau feasibility problem, with any additional
integer-polynomial identities, stabilizes in sufficiently large algebraically
closed characteristics. -/
theorem tableau_stabilization {ι : Type*} {L : Type u} [Finite ι] [Field L] [CharZero L]
    [IsAlgClosed L] {s : ℕ} (p : ℕ)
    (A : Matrix (Fin s) (Fin s) (FreeCommRing ι)) (b : Fin s→FreeCommRing ι)
    (S : Set (FreeCommRing ι)) :
    ∃ E : Finset Nat.Primes, ∀ q : Nat.Primes, q∉E →
      ∀ (K : Type u) [Field K] [CharP K q] [IsAlgClosed K],
        (∃ x : ι→K, (∀ P∈S, FreeCommRing.lift x P=0) ∧
          HasOrder p (A.map (FreeCommRing.lift x)) (FreeCommRing.lift x∘b)) ↔
        (∃ x : ι→L, (∀ P∈S, FreeCommRing.lift x P=0) ∧
          HasOrder p (A.map (FreeCommRing.lift x)) (FreeCommRing.lift x∘b)) := by
  obtain ⟨E,hE⟩ := polynomial_stabilization (L:=L) (S∪orderEquations p A b)
  refine ⟨E,fun q hq K _ _ _=>?_⟩
  simpa only [Set.mem_union, or_imp, forall_and, orderEquations_iff] using hE q hq K

/-- The three triangular tableau classes. A strict common diagonal is
required to be nonzero. -/
inductive TableauShape where
  | explicit | diagonallyImplicit | singlyDiagonallyImplicit

def TableauShape.holds {K : Type*} [Zero K] {s : ℕ} (shape : TableauShape)
    (A : Matrix (Fin s) (Fin s) K) : Prop :=
  (∀ i j, i<j → A i j=0) ∧ match shape with
    | .explicit => ∀ i, A i i=0
    | .diagonallyImplicit => True
    | .singlyDiagonallyImplicit => ∃ γ : K, γ≠0 ∧ ∀ i, A i i=γ

theorem TableauShape.explicit_iff {K : Type*} [Zero K] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) K) :
    TableauShape.explicit.holds A ↔ ERK A := by
  constructor
  · rintro ⟨h,d⟩ i j hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact h i j hlt
    · exact d i
  · intro h
    exact ⟨fun i j hij=>h hij.le,fun i=>h le_rfl⟩

theorem TableauShape.dirk_iff {K : Type*} [Zero K] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) K) :
    TableauShape.diagonallyImplicit.holds A ↔ A.IsLowerTriangular := by
  simp [TableauShape.holds,Matrix.IsLowerTriangular,Matrix.BlockTriangular]

/-- Matrix and weight entries, plus a common diagonal and its reciprocal. -/
abbrev TableauVariables (s : ℕ) := ((Fin s×Fin s) ⊕ Fin s) ⊕ Bool

def symbolicMatrix (s : ℕ) :
    Matrix (Fin s) (Fin s) (FreeCommRing (TableauVariables s)) :=
  fun i j=>FreeCommRing.of (Sum.inl (Sum.inl (i,j)))

def symbolicWeights (s : ℕ) : Fin s→FreeCommRing (TableauVariables s) :=
  fun i=>FreeCommRing.of (Sum.inl (Sum.inr i))

def shapeEquations (s : ℕ) (shape : TableauShape) :
    Set (FreeCommRing (TableauVariables s)) :=
  {P | ∃ i j, i<j ∧ P=symbolicMatrix s i j} ∪
  match shape with
    | .explicit => Set.range (fun i=>symbolicMatrix s i i)
    | .diagonallyImplicit => ∅
    | .singlyDiagonallyImplicit =>
        Set.range (fun i=>symbolicMatrix s i i-FreeCommRing.of (Sum.inr false)) ∪
        {FreeCommRing.of (Sum.inr false)*FreeCommRing.of (Sum.inr true)-1}

theorem shapeEquations_iff {K : Type*} [CommRing K] {s : ℕ} (shape : TableauShape)
    (x : TableauVariables s→K) :
    (∀ P∈shapeEquations s shape, FreeCommRing.lift x P=0) ↔
      (∀ i j, i<j → x (Sum.inl (Sum.inl (i,j)))=0) ∧ match shape with
        | .explicit => ∀ i, x (Sum.inl (Sum.inl (i,i)))=0
        | .diagonallyImplicit => True
        | .singlyDiagonallyImplicit =>
            (∀ i, x (Sum.inl (Sum.inl (i,i)))=x (Sum.inr false)) ∧
            x (Sum.inr false)*x (Sum.inr true)=1 := by
  have hu : (∀ P∈{P | ∃ i j, i<j ∧ P=symbolicMatrix s i j}, FreeCommRing.lift x P=0) ↔
      (∀ i j, i<j → x (Sum.inl (Sum.inl (i,j)))=0) := by
    constructor
    · intro h i j hij
      simpa [symbolicMatrix] using h _ ⟨i,j,hij,rfl⟩
    · rintro h P ⟨i,j,hij,rfl⟩
      simpa [symbolicMatrix] using h i j hij
  cases shape <;> rw [shapeEquations,Set.forall_mem_union,hu] <;>
    simp [symbolicMatrix,sub_eq_zero,and_comm]

theorem shapeFeasible_iff {K : Type*} [Field K] (s p : ℕ) (shape : TableauShape) :
    (∃ x : TableauVariables s→K, (∀ P∈shapeEquations s shape, FreeCommRing.lift x P=0) ∧
      HasOrder p ((symbolicMatrix s).map (FreeCommRing.lift x))
        (FreeCommRing.lift x∘symbolicWeights s)) ↔
    ∃ A : Matrix (Fin s) (Fin s) K, ∃ b, shape.holds A ∧ HasOrder p A b := by
  constructor
  · rintro ⟨x,hs,hp⟩
    refine ⟨_,_,?_,hp⟩
    rw [shapeEquations_iff] at hs
    refine ⟨?_,?_⟩
    · intro i j h
      simpa [symbolicMatrix,Matrix.map_apply] using hs.1 i j h
    · cases shape with
      | explicit =>
          intro i
          simpa [symbolicMatrix,Matrix.map_apply] using hs.2 i
      | diagonallyImplicit => trivial
      | singlyDiagonallyImplicit =>
          obtain ⟨d,h⟩ := hs.2
          refine ⟨x (Sum.inr false),?_,?_⟩
          · intro hz
            rw [hz,zero_mul] at h
            exact zero_ne_one h
          · intro i
            simpa [symbolicMatrix,Matrix.map_apply] using d i
  · rintro ⟨A,b,⟨hu,hd⟩,hp⟩
    have aux (γ invγ : K) :
        let x : TableauVariables s→K := Sum.elim (Sum.elim (fun ij=>A ij.1 ij.2) b)
          (fun t=>if t then invγ else γ)
        ((symbolicMatrix s).map (FreeCommRing.lift x))=A ∧
          (FreeCommRing.lift x∘symbolicWeights s)=b := by
      dsimp
      constructor
      · ext i j
        simp [symbolicMatrix,Matrix.map_apply]
      · funext i
        simp [symbolicWeights]
    cases shape with
    | explicit =>
        let x : TableauVariables s→K := Sum.elim (Sum.elim (fun ij=>A ij.1 ij.2) b) (fun t=>if t then 0 else 0)
        have h := aux 0 0
        refine ⟨x,?_,?_⟩
        · rw [shapeEquations_iff]
          exact ⟨hu,hd⟩
        · rw [show (symbolicMatrix s).map (FreeCommRing.lift x)=A from h.1,
              show FreeCommRing.lift x∘symbolicWeights s=b from h.2]
          exact hp
    | diagonallyImplicit =>
        let x : TableauVariables s→K := Sum.elim (Sum.elim (fun ij=>A ij.1 ij.2) b) (fun t=>if t then 0 else 0)
        have h := aux 0 0
        refine ⟨x,?_,?_⟩
        · rw [shapeEquations_iff]
          exact ⟨hu,trivial⟩
        · rw [show (symbolicMatrix s).map (FreeCommRing.lift x)=A from h.1,
              show FreeCommRing.lift x∘symbolicWeights s=b from h.2]
          exact hp
    | singlyDiagonallyImplicit =>
        obtain ⟨γ,hγ,hd⟩ := hd
        let x : TableauVariables s→K := Sum.elim (Sum.elim (fun ij=>A ij.1 ij.2) b)
          (fun t=>if t then γ⁻¹ else γ)
        have h := aux γ γ⁻¹
        refine ⟨x,?_,?_⟩
        · rw [shapeEquations_iff]
          exact ⟨hu,hd,mul_inv_cancel₀ hγ⟩
        · rw [show (symbolicMatrix s).map (FreeCommRing.lift x)=A from h.1,
              show FreeCommRing.lift x∘symbolicWeights s=b from h.2]
          exact hp

/-- For any fixed order and width, ERK, DIRK and strict SDIRK feasibility
stabilizes outside a finite set of prime characteristics. -/
theorem shape_stabilization {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
    (s p : ℕ) (shape : TableauShape) :
    ∃ E : Finset Nat.Primes, ∀ q : Nat.Primes, q∉E →
      ∀ (K : Type u) [Field K] [CharP K q] [IsAlgClosed K],
        (∃ A : Matrix (Fin s) (Fin s) K, ∃ b, shape.holds A ∧ HasOrder p A b) ↔
        (∃ A : Matrix (Fin s) (Fin s) L, ∃ b, shape.holds A ∧ HasOrder p A b) := by
  obtain ⟨E,hE⟩ := tableau_stabilization (L:=L) p
    (symbolicMatrix s) (symbolicWeights s) (shapeEquations s shape)
  refine ⟨E,fun q hq K _ _ _=>?_⟩
  simpa only [shapeFeasible_iff] using hE q hq K

/-- All cases of a finite menu share a single prime threshold. Taking
all widths up to any known characteristic-zero upper bound gives
stabilization of the corresponding exact stage minimum. -/
theorem finite_menu_stabilization {L : Type u} [Field L] [CharZero L] [IsAlgClosed L]
    {I : Type*} [Fintype I] (s p : I→ℕ) (shape : I→TableauShape) :
    ∃ B : ℕ, ∀ q : Nat.Primes, B<q.val →
      ∀ (K : Type u) [Field K] [CharP K q] [IsAlgClosed K], ∀ i : I,
        (∃ A : Matrix (Fin (s i)) (Fin (s i)) K, ∃ b, (shape i).holds A ∧ HasOrder (p i) A b) ↔
        (∃ A : Matrix (Fin (s i)) (Fin (s i)) L, ∃ b, (shape i).holds A ∧ HasOrder (p i) A b) := by
  classical
  choose E hE using fun i=>shape_stabilization (L:=L) (s i) (p i) (shape i)
  let U := Finset.univ.biUnion E
  refine ⟨U.sup (fun q=>q.val),fun q hq K _ _ _ i=>?_⟩
  apply hE i q ?_ K
  intro h
  have hU : q∈U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  exact (not_le_of_gt hq) (Finset.le_sup hU)

end
end RKResearch.Certified.Graded.AlgebraicTransfer
