module

public import RKCert.ReviewedNative.Chronological.AnchoredThirdGainCrop
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedStableTransfer
public import RKCert.ReviewedNative.Chronological.AnchoredSupportedMixedTransfer
import Lean.Elab.Tactic.Omega

public section

/-! # Both full central intervals cannot occur at grade eighteen -/

namespace RKResearch.Certified.Graded.Chronological

open Module Matrix Reverse

set_option maxHeartbeats 2100000

/-- Cropping the last row of the second full block turns the actual
two-error bank into the already excluded full-plus-supported
geometry, at the stronger width paid by its seventeen inputs. -/
theorem ResidualBand.anchored_third_gain_both_full_no_bank
    {K : Type*} [Field K] {a b p c : ℕ} (P : ResidualBand K 17 2)
    (anchor : P.x 0=0) (origin : ∀ w∈P.W, w 0=0)
    (units : ∀ k : ℕ, 0<k → k≤17 → (k:K)≠0) (top : P.TopPaid)
    (tri : ∀ i j, i.val<j.val → P.B i j=0)
    (a₀ : 0<a) (ab : a≤b) (bp : b≤p) (pc : p≤c) (last : c≤16)
    (wide₁ : b=a+4) (wide₂ : c=p+4) :
    let T₀ := P.bandTransport.vecMulLinear
    let C₀ := (annih P.primitiveSpace).map P.primitiveMatrix.vecMulLinear
    let Y := C₀ ⊓ annih P.W
    rowLevel T₀ Y 0 a=rowLevel T₀ Y 0 b → rowLevel T₀ Y 0 p=rowLevel T₀ Y 0 c →
    2≤rowIngress T₀ 0 a b → 2≤rowIngress T₀ 0 p c → False := by
  classical
  intro T₀ C₀ Y flat₁ flat₂ paid₁ paid₂
  let c' := c-1
  have terminal : c'≤18 := by dsimp only [c']; omega
  have pC : p≤c' := by dsimp only [c']; omega
  have width : c'-1+2*2≤17+1 := by dsimp only [c']; omega
  have live : 2<c'-p := by dsimp only [c']; omega
  obtain ⟨_,_,flatCrop,over⟩ := P.anchored_third_gain_terminal_full_crop origin top tri
    a₀ ab bp pc (last.trans (by decide)) wide₂ flat₁ flat₂ paid₁
  have paidCrop : 2≤rowIngress T₀ 0 p c' := over.symm ▸ paid₂
  let L := (Module.finBasis K ((PhysicalPrefix 18 c' → K) ⧸ prefixErrors P.W c')).equivFun
  obtain ⟨_,_,_,r,U,M,rp,inj,unit,_,pen,transfer,_,_,_⟩ :=
    P.anchored_supported_tight_matrix_transfer_with_final_basis anchor origin units top tri (by decide)
      a₀ ab bp pC terminal width live flat₁ flatCrop paid₁ paidCrop
  let _ : Nonempty (Fin r) := ⟨⟨0,rp⟩⟩
  exact P.anchored_supported_mixed_no_matrix_transfer tri origin top a₀ ab bp pC terminal
    L U M inj unit flat₁ flatCrop paid₁ paidCrop (Or.inl wide₁) pen transfer

end RKResearch.Certified.Graded.Chronological
