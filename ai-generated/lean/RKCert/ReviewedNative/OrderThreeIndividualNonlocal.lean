module
public import RKCert.ReviewedNative.OrderThreeIndividualWidth
public import Mathlib.Algebra.Polynomial.Degree.Units
public import RKCert.ReviewedNative.PrefixLocalization

@[expose] public section
namespace RKResearch.Certified.OrderThreeIndividualNonlocal
open RKResearch FiniteRootedTree PrefixRowModule OrderThreePrefixRing
open scoped Matrix Classical BigOperators FiniteRootedTree Polynomial
noncomputable section
abbrev R := (ZMod 2)[X]
local notation "X" => (Polynomial.X : R)

theorem unit_eq_one (r : R) (h : IsUnit r) : r=1 := by
  obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp h
  have ha1 : a=1 := by
    have hne := ha.ne_zero
    fin_cases a
    · exact (hne rfl).elim
    · rfl
  simp [ha1]

theorem three_stage_formula {S : Type*} [CommRing S]
    (A : Matrix (Fin 3) (Fin 3) S) (b : Fin 3→S)
    (hA : ∀ i j,i≤j→A i j=0) :
    read3 (outputPrefix A b 3) =
      ![b 0+b 1+b 2,b 1*A 1 0+b 2*(A 2 0+A 2 1),
        b 1*(A 1 0)^2+b 2*(A 2 0+A 2 1)^2,b 2*A 2 1*A 1 0] := by
  have he : A=!![0,0,0;A 1 0,0,0;A 2 0,A 2 1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA]
  conv_lhs => rw [he]
  funext i
  fin_cases i <;> simp [read3,outputPrefix,t1,t2,tB,tC,Φ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem cubic_not_boolean_defect (c : R) : c^2-c≠X^3+X^2 := by
  intro h
  have hdeg : (X^3+X^2).natDegree=3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  by_cases hc : c.natDegree=0
  · have he : c=Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hc
    rw [he,←Polynomial.C_pow,←Polynomial.C_sub] at h
    have he' := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_C,hdeg] at he'
    omega
  · have hlt : c.natDegree<(c^2).natDegree := by rw [Polynomial.natDegree_pow]; omega
    have he := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,Polynomial.natDegree_pow,hdeg] at he
    omega

theorem no_three (A : Matrix (Fin 3) (Fin 3) R) (b : Fin 3→R)
    (hA : ∀ i j,i≤j → A i j=0) :
    read3 (outputPrefix A b 3) ≠ ![0,0,X^3+X^2,1] := by
  intro h
  rw [three_stage_formula A b hA] at h
  have hL := congrFun h 3
  change b 2*A 2 1*A 1 0=1 at hL
  have hu : IsUnit (b 2*A 2 1*A 1 0) := hL ▸ isUnit_one
  obtain ⟨hu',h10⟩ := IsUnit.mul_iff.mp hu
  obtain ⟨hb,h21⟩ := IsUnit.mul_iff.mp hu'
  have hb := unit_eq_one _ hb
  have h21 := unit_eq_one _ h21
  have h10 := unit_eq_one _ h10
  have hM := congrFun h 1
  change b 1*A 1 0+b 2*(A 2 0+A 2 1)=0 at hM
  have hB := congrFun h 2
  change b 1*(A 1 0)^2+b 2*(A 2 0+A 2 1)^2=X^3+X^2 at hB
  rw [hb,h21,h10] at hM hB
  have hh : (A 2 0+1)^2-(A 2 0+1)=X^3+X^2 := by linear_combination hB-hM
  exact cubic_not_boolean_defect _ hh

theorem four_stage_witness :
    ∃ A : Matrix (Fin 4) (Fin 4) R,∃ b : Fin 4→R,
      (∀ i j,i≤j→A i j=0) ∧ read3 (outputPrefix A b 3)=![0,0,X^3+X^2,1] := by
  let A : Matrix (Fin 4) (Fin 4) R := !![0,0,0,0;1,0,0,0;1,1,0,0;X,0,0,0]
  let b : Fin 4→R := ![1+X+X^2,X^2,1,X]
  refine ⟨A,b,?_,?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
  · have htwo : (2:R)=0 := by
      change Polynomial.C (2:ZMod 2)=0
      rw [show (2:ZMod 2)=0 by decide,Polynomial.C_0]
    have hone : (1:R)+1=0 := (show (1:R)+1=2 by ring).trans htwo
    funext i
    fin_cases i <;> simp [read3,outputPrefix,t1,t2,tB,tC,Φ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,A,b,hone]
      <;> ring_nf <;> simp [htwo]

/-- This prescription has a four-stage explicit realization but no
three-stage one, and its image in every local coefficient ring has
a three-stage explicit realization. In particular this applies to
every maximal localization. -/
theorem exact_nonlocal_gap :
    ∃ f : Prefix R 3,
      (∃ A : Matrix (Fin 4) (Fin 4) R,∃ b : Fin 4→R,
        (∀ i j,i≤j→A i j=0) ∧ outputPrefix A b 3=f) ∧
      (¬∃ A : Matrix (Fin 3) (Fin 3) R,∃ b : Fin 3→R,
        (∀ i j,i≤j→A i j=0) ∧ outputPrefix A b 3=f) ∧
      (∀ (S : Type) [CommRing S] [IsLocalRing S] (g : R→+*S),
        ∃ A : Matrix (Fin 3) (Fin 3) S,∃ b : Fin 3→S,
          (∀ i j,i≤j→A i j=0) ∧ outputPrefix A b 3=PrefixLocalization.mapPrefix g f) := by
  obtain ⟨A,b,hA,hread⟩ := four_stage_witness
  let f := outputPrefix A b 3
  refine ⟨f,⟨A,b,hA,rfl⟩,?_,?_⟩
  · rintro ⟨A',b',hA',he⟩
    exact no_three A' b' hA' ((congrArg read3 he).trans hread)
  · intro S _ _ g
    letI : Subsingleton {J : Ideal S // J.IsMaximal} :=
      ⟨fun a b=>Subtype.ext ((IsLocalRing.eq_maximalIdeal a.property).trans
        (IsLocalRing.eq_maximalIdeal b.property).symm)⟩
    exact OrderThreeIndividualWidth.semilocal_individual_three _
      (PrefixLocalization.mapPrefix_mem g (outputPrefix_mem A b 3))


end
end RKResearch.Certified.OrderThreeIndividualNonlocal
