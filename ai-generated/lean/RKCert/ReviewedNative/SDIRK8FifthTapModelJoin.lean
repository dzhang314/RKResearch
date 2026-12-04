module

public import RKCert.ReviewedNative.GradedFourthStageMoment
public import RKCert.ReviewedNative.SDIRK8FifthTapPhysicalRow
public import RKCert.ReviewedNative.SDIRK8FifthTapModelEntries

@[expose] public section

namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
open CausalFour DepthNine.Frame FourthTaps
variable {I K : Type*} [Fintype I] [Field K] [CharZero K] {M : (I→K)→ₗ[K](I→K)} {p : Fin 10→I}

def fifthFromLower (g t h y diff r w m₁ m₂ : K) : Fin 4→K :=
  let c:=cramerPair g t y diff r w
  solvedRow t h y c.1 c.2 (headValue g t h (t*m₁+2*t*m₂)) (headNext g t y c.1 c.2)

theorem computed_fifth (T : Chain M p) {g t a r w : K} (ng : g≠0) (nt : t≠0)
    (z h : I→K) (live : ∀j,z (firstFive p j)≠0) (laws : OpeningLaws M h z g t)
    (h₀ : h (p 0)=0) (h₁ : h (p 1)=t) (h₂ : h (p 2)=2*t)
    (early : ∀j:Fin 3,rawHead M h z g t (p (Fin.castAdd 7 j))=0)
    (step : M (rawHead M h z g t) (p 4)≠0)
    (spectral : w*(h (p 4)+g-a)*rawHead M h z g t (p 4)=r*M (rawHead M h z g t) (p 4))
    (gate : r*clockGate g (t/g) (h (p 4)+g)+6*beta (t/g)*feed (t/g)*w*(h (p 4)+g-a)≠0) :
    let N:=T.prefixMatrix z
    let B:=headValue g t (h (p 3)) (t*N 3 1+2*t*N 3 2)
    B≠0 ∧ ![N 4 0,N 4 1,N 4 2,N 4 3]=
      fifthFromLower g t (h (p 3)) (h (p 4)) (h (p 4)+g-a) r w (N 3 1) (N 3 2):=by
  let S:=sampleFive p z
  let N:=T.prefixMatrix z
  let v:=cramerPair g t (h (p 4)) (h (p 4)+g-a) r w
  let B:=rawHead M h z g t
  let H:=headValue g t (h (p 3)) (t*N 3 1+2*t*N 3 2)
  have q₃ : S B 3=H:=by
    change rawHead M h z g t (p 3)/z (p 3)=_
    rw [scaled_head (p 3) ng laws.seed (live 3)]
    change headValue g t (h (p 3)) (S (M (M z)) 3)=_
    rw [T.fourth_moment z h live laws.seed h₀ h₁ h₂]
  obtain ⟨mu,mv,mh⟩:=normalized_cramers (p 4) ng (live 4) laws spectral gate
  have u : S (M (M z)) 4=v.1:=mu
  have v₂ : S (M (h*(h*z))) 4=v.2:=mv
  have z₁ : S (M B) 4=headNext g t (h (p 4)) v.1 v.2:=mh
  have ans:=normalized_fifth_row T nt z h B live laws.seed h₀ h₁ h₂ (early 0) (early 1) (early 2) step
  change S B 3≠0 ∧ ![N 4 0,N 4 1,N 4 2,N 4 3]=
    solvedRow t (h (p 3)) (h (p 4)) (S (M (M z)) 4) (S (M (h*(h*z))) 4) (S B 3) (S (M B) 4) at ans
  rw [q₃,u,v₂,z₁] at ans
  exact ans

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
