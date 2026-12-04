module

public import RKCert.ReviewedNative.SDIRK8FifthTapFullMatrix
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalFifth

@[expose] public section

/-! The full local strict matrix is the regular-pencil matrix, including
all middle and fifth skip taps. Its only inputs are g, the opening increment,
the two following abscissae and the integer table of the vertical branch. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
open CausalFour Frame DelayedRatio DelayedRatio.FourthTaps DelayedRatio.FifthTaps
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {p : Fin 10→I}

def reconstructed (d : CellData) (g t a x : K) : Matrix (Fin 5) (Fin 5) K :=
  solvedMatrix g t (a-g) (x-g) (x-a) (-(modelTable d g (t/g) a .hop true false)) (modelTable d g (t/g) 0 .hop false false)

theorem physical_matrix (d : CellData) (T : Chain M p) {g t a x : K} (ng : g≠0) (nt : t≠0)
    (z h : I→K) (live : ∀j,z (firstFive p j)≠0) (laws : OpeningLaws M h z g t)
    (h₀ : h (p 0)=0) (h₁ : h (p 1)=t) (h₂ : h (p 2)=2*t) (h₃ : h (p 3)=a-g) (h₄ : h (p 4)=x-g)
    (early : ∀j:Fin 3,rawHead M h z g t (p (Fin.castAdd 7 j))=0)
    (tap : TapReads T.window z g t) (mid : FourthReads T.window z g t (h (p 3)))
    (placement : Physical d g (t/g) a x (rawHead M h z g t (p 4)) (M (rawHead M h z g t) (p 4)))
    (gate : gateValue d g (t/g) a x≠0) : T.prefixMatrix z=reconstructed d g t a x:=by
  let r:= -(modelTable d g (t/g) a .hop true false)
  let w:=modelTable d g (t/g) 0 .hop false false
  have ex : h (p 4)+g=x:=by rw [h₄,sub_add_cancel]
  have sp : w*(h (p 4)+g-a)*rawHead M h z g t (p 4)=r*M (rawHead M h z g t) (p 4):=by
    rw [ex]
    exact placement.2.1
  have gate' : r*clockGate g (t/g) (h (p 4)+g)+6*beta (t/g)*feed (t/g)*w*(h (p 4)+g-a)≠0:=by
    rw [ex]
    exact gate
  obtain ⟨_,recov⟩:=computed_fifth T ng nt z h live laws h₀ h₁ h₂ early placement.2.2 sp gate'
  rw [ex,h₃,h₄] at recov
  rw [h₃] at mid
  exact matrix_from_rows T z g t (a-g) (x-g) (x-a) r w tap mid recov

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.Fifth
