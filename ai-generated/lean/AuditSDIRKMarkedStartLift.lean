module

import RKCert.ReviewedNative.SDIRKMarkedStartLift

open RKResearch RKResearch.Certified.SDIRKReusableCohorts RKResearch.Certified.TwoOrderMomentTail
  RKResearch.Certified.NewtonTail RKResearch.Certified.ParametricNodalMoments

/-- The actual first marked state follows from the verified seed,
with its planned scalar quadrature and prep gate but no old-SDIRK
or stage-purity assumption. -/
private theorem marked199_from_paidSeed {K : Type*} [Field K]
    (box : Finset K) (large : 592<box.card) (paid : (Nat.factorial 199 : K) ≠ 0)
    (w c : (Empty ⊕ Fin 101) ⊕ Fin 99 → K)
    (knots : c ∘ Sum.inr = reflectedSite 1) (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (quad : ∀ j : ℕ, j<199 → RKResearch.Certified.TwoOrderMomentTail.read w c j 1 = 1/((j+1 : ℕ) : K))
    (prepDistinct : Function.Injective (fun i : Fin 2 => c (Sum.inl (Sum.inr (i.castAdd 99)))))
    (prepGate : MvPolynomial.eval (fun i : Fin 2 => c (Sum.inl (Sum.inr (i.castAdd 99))))
      (sampleGramGate Finset.univ 97) ≠ 0) :
    ∃ (A' : Matrix (Fin 10001) (Fin 10001) K) (b' : Fin 10001 → K)
      (C' : StageCohort A' (fun i : Fin 99 => c (Sum.inl (Sum.inr (i.natAdd 2)))) 101),
      A'.IsLowerTriangular ∧ (∀ i, A' i i=1) ∧ HasOrder 199 A' b' ∧
      ∀ i, C'.stage i = protectedChronologicalEquiv 9801 101 99 (Sum.inr (Sum.inl (i.natAdd 2))) := by
  have paidOld : (Nat.factorial 197 : K) ≠ 0 := by
    obtain ⟨j,hj⟩ := Nat.factorial_dvd_factorial (show 197≤199 by decide)
    intro dead
    apply paid
    rw [hj,Nat.cast_mul,dead,zero_mul]
  obtain ⟨A,b,lower,diag,hold,_⟩ := exists_paidDiagonalOneOddBootstrap_on_box 98 box large paidOld
  obtain ⟨A',b',C',l,d,h,_,_,loc⟩ :=
    exists_paidFirstMarkedHeadLift (n:=99) (high:=99) (by decide) hold paid
      1 one_ne_zero lower diag w c knots nonzero quad prepDistinct prepGate
  exact ⟨A',b',C',l,d,h,loc⟩

#check @exists_paidFreshHead_of_preparedDecoder
#check @exists_paidFirstMarkedHeadLift
#check @marked199_from_paidSeed
#print axioms exists_paidFreshHead_of_preparedDecoder
#print axioms exists_paidFirstMarkedHeadLift
#print axioms marked199_from_paidSeed
