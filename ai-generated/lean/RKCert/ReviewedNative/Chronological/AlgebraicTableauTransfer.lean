module
public import RKCert.ReviewedNative.Chronological.DenseAsymptotic
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section
namespace RKResearch.Certified.Graded.DenseLift

open Matrix MvPolynomial
open scoped Matrix
noncomputable section

/-- Every polynomial identity of a finite tuple over a characteristic-zero
field holds at a suitable tuple over any algebraically closed characteristic-zero
field. The conclusion does not preserve inequalities or arbitrary nonidentities. -/
theorem exists_specialization {ι L K : Type*} [Finite ι] [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] (x : ι→L) :
    ∃ y : ι→K, ∀ P : MvPolynomial ι ℚ, aeval x P=0 → aeval y P=0 := by
  let I := RingHom.ker (aeval (R:=ℚ) x).toRingHom
  have hI : I ≠ ⊤ := RingHom.ker_ne_top _
  obtain ⟨J,hJ,hIJ⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  refine ⟨y,fun P hP=>?_⟩
  have h : P ∈ J := hIJ hP
  rw [hy] at h
  exact h y (Set.mem_singleton y)

/-- Finitely many nonvanishing polynomial constraints can be preserved as
well, by adjoining one reciprocal variable for each of them. -/
theorem exists_specialization_with_guards {ι τ L K : Type*} [Finite ι] [Finite τ]
    [Field L] [CharZero L] [Field K] [CharZero K] [IsAlgClosed K]
    (x : ι→L) (G : τ→MvPolynomial ι ℚ) (hG : ∀ i, aeval x (G i)≠0) :
    ∃ y : ι→K, (∀ P : MvPolynomial ι ℚ, aeval x P=0 → aeval y P=0) ∧
      ∀ i, aeval y (G i)≠0 := by
  let x' : ι⊕τ→L := Sum.elim x (fun i=>(aeval x (G i))⁻¹)
  obtain ⟨z,hz⟩ := exists_specialization (K:=K) x'
  let y := z∘Sum.inl
  have hx : x'∘Sum.inl=x := rfl
  refine ⟨y,?_,?_⟩
  · intro P hP
    have h := hz (rename Sum.inl P) (by rw [aeval_rename,hx,hP])
    simpa only [aeval_rename,y] using h
  · intro i hi
    let Q : MvPolynomial (ι⊕τ) ℚ := rename Sum.inl (G i)*X (Sum.inr i)-1
    have hQ : aeval x' Q=0 := by
      simp only [Q,map_sub,map_mul,aeval_rename,hx,aeval_X,map_one,x',Sum.elim_inr]
      rw [mul_inv_cancel₀ (hG i),sub_self]
    have h := hz Q hQ
    simp only [Q,map_sub,map_mul,aeval_rename,aeval_X,map_one] at h
    change aeval y (G i)*z (Sum.inr i)-1=0 at h
    rw [hi,zero_mul,zero_sub] at h
    exact one_ne_zero (neg_eq_zero.mp h)

/-- A single algebraic specialization preserves order, the entire zero
pattern of the tableau, and equality relations among matrix entries. In
particular it preserves explicitness, lower triangularity and a nonzero
common diagonal. No order on the target field is required. -/
theorem exists_tableau_over_algClosed {L K : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] {p s : ℕ}
    (A : Matrix (Fin s) (Fin s) L) (b : Fin s→L)
    (hb : RKResearch.HasOrder p A b) :
    ∃ A' : Matrix (Fin s) (Fin s) K, ∃ b', RKResearch.HasOrder p A' b' ∧
      (∀ i j, A' i j=0 ↔ A i j=0) ∧ (∀ i, b' i=0 ↔ b i=0) ∧
      (∀ i j k l, A i j=A k l → A' i j=A' k l) := by
  let ι := (Fin s × Fin s) ⊕ Fin s
  let AP : Matrix (Fin s) (Fin s) (MvPolynomial ι ℚ) := fun i j=>X (Sum.inl (i,j))
  let bP : Fin s→MvPolynomial ι ℚ := fun i=>X (Sum.inr i)
  let x : ι→L := Sum.elim (fun ij=>A ij.1 ij.2) b
  let τ := {i : ι // x i≠0}
  obtain ⟨y,hy,hne⟩ := exists_specialization_with_guards (K:=K) x
    (fun i : τ=>X i.val) (fun i=>by simpa using i.property)
  let f : MvPolynomial ι ℚ →+* L := (aeval x).toRingHom
  let g : MvPolynomial ι ℚ →+* K := (aeval y).toRingHom
  have ha0 : AP.map f=A := by
    ext i j
    change aeval x (X (Sum.inl (i,j)))=A i j
    simp [x]
  have hb0 : f∘bP=b := by funext i; simp [bP,f,x]
  have support (i : ι) : y i=0 ↔ x i=0 := by
    constructor
    · intro h
      by_contra hn
      have h' := hne (⟨i,hn⟩ : τ)
      exact h' (by simpa using h)
    · intro h
      have h' := hy (X i) (by simpa using h)
      simpa using h'
  refine ⟨AP.map g,g∘bP,?_,?_,?_,?_⟩
  · intro t ht
    let P := (t.factorial : MvPolynomial ι ℚ)*(bP ⬝ᵥ RKResearch.Φ t AP)-1
    have hp : f P=0 := by
      simp only [P,map_sub,map_mul,map_natCast,RingHom.map_dotProduct,
        RKResearch.map_Φ,map_one,ha0,hb0,sub_eq_zero]
      exact hb t ht
    have h := hy P hp
    change g P=0 at h
    simpa only [P,map_sub,map_mul,map_natCast,RingHom.map_dotProduct,
      RKResearch.map_Φ,map_one,sub_eq_zero] using h
  · intro i j
    change aeval y (X (Sum.inl (i,j)))=0 ↔ A i j=0
    simpa [x] using support (Sum.inl (i,j))
  · intro i
    simpa [bP,g,x] using support (Sum.inr i)
  · intro i j k l he
    have h : f (AP i j-AP k l)=0 := by
      rw [map_sub,sub_eq_zero]
      change AP.map f i j=AP.map f k l
      rw [ha0]
      exact he
    have hh := hy (AP i j-AP k l) h
    change g (AP i j-AP k l)=0 at hh
    change g (AP i j)=g (AP k l)
    simpa only [map_sub,sub_eq_zero] using hh

theorem exists_erk_over_algClosed {L K : Type*} [Field L] [CharZero L]
    [Field K] [CharZero K] [IsAlgClosed K] {p s : ℕ}
    (A : Matrix (Fin s) (Fin s) L) (b : Fin s→L) (hA : RKResearch.ERK A)
    (hb : RKResearch.HasOrder p A b) :
    ∃ A' : Matrix (Fin s) (Fin s) K, ∃ b', RKResearch.ERK A' ∧ RKResearch.HasOrder p A' b' := by
  obtain ⟨A',b',h,z,_,_⟩ := exists_tableau_over_algClosed (K:=K) A b hb
  exact ⟨A',b',fun _ _ hij=>(z _ _).2 (hA hij),h⟩

/-- Every characteristic-zero commutative ring has a characteristic-zero
prime quotient: choose a prime disjoint from the nonzero natural multiples
of the identity. -/
theorem exists_charZero_prime (R : Type*) [CommRing R] [CharZero R] :
    ∃ P : Ideal R, P.IsPrime ∧ CharZero (R ⧸ P) := by
  let S : Submonoid R := {
    carrier := {x | ∃ n : ℕ, n≠0 ∧ (n:R)=x}
    one_mem' := ⟨1,by decide,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
      exact ⟨m*n,Nat.mul_ne_zero hm hn,by simp⟩ }
  have hS : Disjoint ((⊥ : Ideal R) : Set R) S := by
    rw [Set.disjoint_left]
    intro x hx hs
    obtain ⟨n,hn,he⟩ := hs
    have hz : x=0 := by simpa using hx
    exact hn (Nat.cast_eq_zero.mp (he.trans hz))
  obtain ⟨P,hP,_,hdisj⟩ := Ideal.exists_le_prime_disjoint (I:=⊥) S hS
  refine ⟨P,hP,charZero_of_inj_zero ?_⟩
  intro n hn
  by_contra h
  have hm : (n:R)∈P := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using hn)
  exact Set.disjoint_left.mp hdisj hm (show (n:R)∈S from ⟨n,h,rfl⟩)

/-- A tableau over a characteristic-zero ring specializes to an algebraically
closed characteristic-zero field. Zero entries and equalities survive, as
do nonvanishing unit entries (arbitrary nonunits can vanish). -/
theorem exists_ring_tableau_over_algClosed {R K : Type*} [CommRing R] [CharZero R]
    [Field K] [CharZero K] [IsAlgClosed K] {p s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (b : Fin s→R) (hb : RKResearch.HasOrder p A b) :
    ∃ A' : Matrix (Fin s) (Fin s) K, ∃ b', RKResearch.HasOrder p A' b' ∧
      (∀ i j, A i j=0 → A' i j=0) ∧ (∀ i, b i=0 → b' i=0) ∧
      (∀ i j k l, A i j=A k l → A' i j=A' k l) ∧
      (∀ i j, IsUnit (A i j) → A' i j≠0) := by
  obtain ⟨P,hP,hchar⟩ := exists_charZero_prime R
  let : P.IsPrime := hP
  let : CharZero (R ⧸ P) := hchar
  let L := FractionRing (R ⧸ P)
  let : CharZero L := charZero_of_inj_zero (fun n hn=>by
    have hq : (n : R ⧸ P)=0 := by
      apply IsFractionRing.injective (R ⧸ P) L
      simpa using hn
    exact Nat.cast_eq_zero.mp hq)
  let f : R →+* L := (algebraMap (R ⧸ P) L).comp (Ideal.Quotient.mk P)
  obtain ⟨A',b',h,z,w,e⟩ := exists_tableau_over_algClosed (K:=K)
    (A.map f) (f∘b) (hb.map f)
  refine ⟨A',b',h,?_,?_,?_,?_⟩
  · intro i j hz
    apply (z i j).2
    change f (A i j)=0
    rw [hz,map_zero]
  · intro i hz
    apply (w i).2
    change f (b i)=0
    rw [hz,map_zero]
  · intro i j k l he
    apply e
    change f (A i j)=f (A k l)
    rw [he]
  · intro i j hu hz
    have hn : f (A i j)≠0 := (hu.map f).ne_zero
    exact hn ((z i j).1 hz)


theorem exists_erk_sharpCost_algClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (p : ℕ) : ∃ A : Matrix (Fin (sharpCost p)) (Fin (sharpCost p)) K,
      ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b := by
  obtain ⟨A,b,hA,hb⟩ := exists_erk_sharpCost p
  exact exists_erk_over_algClosed A b hA hb

theorem rk_sharp_bracket_algClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (ε : ℚ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ p≥N,
      (∀ (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
        (A : Matrix (Fin n) (Fin n) R) (b : Fin n→R),
        RKResearch.HasOrder p A b → A.IsLowerTriangular →
        (2-ε)*(p:ℚ)^3≤9*(n:ℚ)^2) ∧
      (∃ s : ℕ, 9*(s:ℚ)^2≤(2+ε)*(p:ℚ)^3 ∧
        ∃ A : Matrix (Fin s) (Fin s) K, ∃ b, RKResearch.ERK A ∧ RKResearch.HasOrder p A b) := by
  obtain ⟨N,hN⟩ := rk_sharp_bracket ε hε
  refine ⟨N,fun p hp=>⟨(hN p hp).1,?_⟩⟩
  obtain ⟨s,hs,A,b,hA,hb⟩ := (hN p hp).2
  exact ⟨s,hs,exists_erk_over_algClosed A b hA hb⟩

end
end RKResearch.Certified.Graded.DenseLift
