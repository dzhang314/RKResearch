module
public import ERK12WidthEighteenMinimumLiteralRawEightCut11MomentBasis
public import ERK12WidthEighteenMinimumLiteralRawEightCut11PureSevenProfile

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial CardinalPair
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b v : Fin 18→K}

omit [CharZero K] in
private theorem raw_eight_moment_projection_read
    (M : Fin 3→K[X] →ₗ[K] K) (B : Fin 3→K[X])
    (mB : ∀ k j : Fin 3,M k (B j)=if k=j then 1 else 0)
    (a : Fin 3→K) (k : Fin 3) :
    M k (∑ j : Fin 3,a j • B j)=a k := by
  rw [map_sum]
  have term (j : Fin 3) : M k (a j • B j)=a j*(if k=j then 1 else 0) := by
    rw [map_smul,mB,smul_eq_mul]
  simp only [term]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp
  · intro j _ ne
    rw [ite_eq_right ne.symm,mul_zero]

private theorem raw_eight_moment_factor_at
    (M : Fin 3→K[X] →ₗ[K] K) (Δ : K[X] →ₗ[K] (Fin 18→K))
    (B : Fin 3→K[X]) (dB : ∀ j,(B j).natDegree≤5)
    (mB : ∀ k j : Fin 3,M k (B j)=if k=j then 1 else 0) (i : Fin 18)
    (vanish : ∀ Q : K[X],Q.natDegree≤5 → (∀ k,M k Q=0) → Δ Q i=0)
    (P : K[X]) (dP : P.natDegree≤5) :
    Δ P i=∑ k : Fin 3,M k P*Δ (B k) i := by
  let T : K[X] := ∑ j : Fin 3,M j P • B j
  have deg : T.natDegree≤5 := natDegree_sum_le_of_forall_le Finset.univ
    (fun j=>M j P • B j) (fun j _=>(natDegree_smul_le (M j P) (B j)).trans (dB j))
  have qD : (P-T).natDegree≤5 := (natDegree_sub_le _ _).trans (max_le dP deg)
  have paid (k : Fin 3) : M k (P-T)=0 := by
    have mT : M k T=M k P := raw_eight_moment_projection_read M B mB (fun j=>M j P) k
    rw [map_sub,mT,sub_self]
  have qZ := vanish (P-T) qD paid
  rw [map_sub,Pi.sub_apply] at qZ
  have dT : Δ T=∑ j : Fin 3,Δ (M j P • B j) := map_sum _ _ _
  rw [sub_eq_zero.mp qZ,dT,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun (map_smul Δ (M j P) (B j)) i
  simpa only [Pi.smul_apply,smul_eq_mul] using h

private theorem raw_eight_fin3_zeros (F : ℕ→K) (h : ∀ k : Fin 3,F k.val=0) :
    F 0=0 ∧ F 1=0 ∧ F 2=0 := ⟨h 0,h 1,h 2⟩

private theorem raw_eight_clipped_vanish_at
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b)
    (i : Fin 18) (allowed : i=0 ∨ b i≠0) (Q : K[X]) (qD : Q.natDegree≤5)
    (paid : ∀ j : Fin 3,rawEightOffUnitMoment A b v j.val Q=0) :
    rawEightClippedAdvance A b Q i=0 := by
  have hz := raw_eight_fin3_zeros (fun k=>rawEightOffUnitMoment A b v k Q) paid
  have qu : rawEightClippedAdvance A b Q∈zeroSpace A 6 :=
    actual_raw_eight_clipped_advance_six (A:=A) (b:=b) (v:=v)
      strict ho f6 last axis raw eight vThree outside Q qD hz.1 hz.2.1 hz.2.2
  rcases allowed with rfl|live
  · exact LinearMap.mem_ker.mp (origin_zeroSpace strict 6 qu)
  · exact (mul_eq_zero.mp (mem_ghostSpace.mp (raw qu) i)).resolve_left live

theorem actual_raw_eight_clipped_read_from_moment_basis
    (strict : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (axis : coordinate (K:=K) t∈treeSpace A 6)
    (raw : zeroSpace A 6≤ghostSpace b) (eight : ((physicalZeroSites b).erase 0).card=8)
    (vThree : v∈primitiveBack A b 3) (outside : v∉minimumLiteralAllowedDual A b)
    (B : Fin 3→K[X]) (dB : ∀ j,(B j).natDegree≤5)
    (mB : ∀ k j : Fin 3,rawEightOffUnitMoment A b v k.val (B j)=if k=j then 1 else 0)
    (P : K[X]) (dP : P.natDegree≤5) (i : Fin 18) (allowed : i=0 ∨ b i≠0) :
    rawEightClippedAdvance A b P i=∑ k : Fin 3,rawEightOffUnitMoment A b v k.val P*
      rawEightClippedAdvance A b (B k) i :=
  raw_eight_moment_factor_at (K:=K) (fun k : Fin 3=>rawEightOffUnitMoment A b v k.val) (rawEightClippedAdvance A b) B dB mB i
    (raw_eight_clipped_vanish_at (A:=A) (b:=b) (v:=v) strict ho f6 last axis raw eight
      vThree outside i allowed) P dP

#print axioms actual_raw_eight_clipped_read_from_moment_basis

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
