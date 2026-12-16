module

public import RKCert.ReviewedNative.Chronological.RationalRegularMatrixJets
public import RKCert.ReviewedNative.Chronological.EarlyPivotCoefficientCancellation

public section

/-! # Two retained coefficients cancel the regular rank-one correction -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K I J η β : Type*} [Field K] [Fintype I] [Fintype J] [Fintype β] [DecidableEq β]

/-- The projected regular head and block equations cancel their
rank-one correction as soon as the literal pivot residue is live. -/
theorem rational_early_pivot_cancel
    (Q D : Matrix η I K) (L C : Matrix J J K) (Cₐ : Matrix I I K) (A F : Matrix J I K)
    (G : Matrix β β (RatFunc K)) (H : Matrix I β (RatFunc K)) (V : Matrix J β (RatFunc K))
    (p : I) (δ : J → K) (l : β → RatFunc K)
    (regG : ∀ i j, (G i j).intDegree≤0) (regH : ∀ i j, (H i j).intDegree≤0)
    (regV : ∀ i j, (V i j).intDegree≤0) (regL : ∀ j, (l j).intDegree≤0)
    (nil : L*L=0) (commute : L*C=C*L)
    (detect : Disjoint (D.mulVecLin.ker ⊓ (LinearMap.proj p : (I → K) →ₗ[K] K).ker)
      (L*A).mulVecLin.ker)
    (unit : IsUnit (G.map infinityResidue)) (kill : δ∈L.mulVecLin.ker)
    (livePivot : infinityResidue ∘ l≠0) (zeroPivot : H p=0) :
    let τ := algebraMap K (RatFunc K)
    let s : RatFunc K := RatFunc.X⁻¹
    let SH := H.map (parameterShift (1:K))*G
    let SV := V.map (parameterShift (1:K))*G
    D.map τ*H=s • (Q.map τ*SH) →
    L.map τ*V+A.map τ*H=s • (SV-F.map τ*SH) →
    SV-C.map τ*V=F.map τ*(SH-Cₐ.map τ*H)+vecMulVec (τ ∘ δ) l →
    δ=0 := by
  classical
  intro τ s SH SV head primitive clock
  have sh := regularMatrix_transfer_jets (1:K) H G regH regG
  have sv := regularMatrix_transfer_jets (1:K) V G regV regG
  change (∀ i j, (SH i j).intDegree≤0) ∧ _ at sh
  change (∀ i j, (SV i j).intDegree≤0) ∧ _ at sv
  have dh := regularMatrix_constant_read_jets D H regH
  have qh := regularMatrix_constant_read_jets Q SH sh.1
  have hread := regularMatrix_inverse_scale_jets (Q.map τ*SH) qh.1
  have head₀ := congrArg (fun W : Matrix η β (RatFunc K) => W.map infinityResidue) head
  rw [dh.2.1,hread.2.1] at head₀
  have head₁ := congrArg (fun W : Matrix η β (RatFunc K) => W.map infinityFirstJet) head
  rw [dh.2.2,hread.2.2,qh.2.1,sh.2.1,← Matrix.mul_assoc] at head₁
  have lv := regularMatrix_constant_read_jets L V regV
  have ah := regularMatrix_constant_read_jets A H regH
  have lhs := regularMatrix_add_jets (L.map τ*V) (A.map τ*H) lv.1 ah.1
  have fh := regularMatrix_constant_read_jets F SH sh.1
  have rhs := regularMatrix_sub_jets SV (F.map τ*SH) sv.1 fh.1
  have pread := regularMatrix_inverse_scale_jets (SV-F.map τ*SH) rhs.1
  have primitive₀ := congrArg (fun W : Matrix J β (RatFunc K) => W.map infinityResidue) primitive
  rw [lhs.2.1,lv.2.1,ah.2.1,pread.2.1] at primitive₀
  have primitive₁ := congrArg (fun W : Matrix J β (RatFunc K) => W.map infinityFirstJet) primitive
  rw [lhs.2.2,lv.2.2,ah.2.2,pread.2.2,rhs.2.1,fh.2.1,sv.2.1,sh.2.1,
    ← Matrix.mul_assoc,← Matrix.sub_mul] at primitive₁
  have cv := regularMatrix_constant_read_jets C V regV
  have cl := regularMatrix_sub_jets SV (C.map τ*V) sv.1 cv.1
  have cah := regularMatrix_constant_read_jets Cₐ H regH
  have cr := regularMatrix_sub_jets SH (Cₐ.map τ*H) sh.1 cah.1
  have fcr := regularMatrix_constant_read_jets F (SH-Cₐ.map τ*H) cr.1
  have dl := regularMatrix_const_outer_jets δ l regL
  have combined := regularMatrix_add_jets (F.map τ*(SH-Cₐ.map τ*H)) (vecMulVec (τ ∘ δ) l)
    fcr.1 dl.1
  have clock₀ := congrArg (fun W : Matrix J β (RatFunc K) => W.map infinityResidue) clock
  rw [cl.2.1,cv.2.1,sv.2.1,combined.2.1,fcr.2.1,cr.2.1,cah.2.1,sh.2.1,dl.2.1] at clock₀
  have clock₁ := congrArg (fun W : Matrix J β (RatFunc K) => W.map infinityFirstJet) clock
  rw [cl.2.2,cv.2.2,sv.2.2,combined.2.2,fcr.2.2,cr.2.2,cah.2.2,sh.2.2,dl.2.2] at clock₁
  have zeroH₀ : H.map infinityResidue p=0 := by
    funext j
    change infinityResidue (H p j)=0
    rw [zeroPivot,Pi.zero_apply]
    exact infinityResidue_eq_zero_of_below (Or.inl rfl)
  have zeroH₁ : H.map infinityFirstJet p=0 := by
    funext j
    change infinityFirstJet (H p j)=0
    rw [zeroPivot,Pi.zero_apply,← map_zero RatFunc.C,infinityFirstJet_const]
  exact early_pivot_cancel_of_regular_coefficients Q D L C Cₐ A F (G.map infinityResidue)
    (G.map infinityFirstJet) (H.map infinityResidue) (H.map infinityFirstJet)
    (V.map infinityResidue) (V.map infinityFirstJet) p δ (infinityResidue ∘ l)
    (infinityFirstJet ∘ l) nil commute detect unit kill livePivot zeroH₀ zeroH₁
    head₀ head₁ primitive₀ primitive₁ clock₀ clock₁

end RKResearch.Certified.Graded.Chronological
