module

public import RKCert.ReviewedNative.GradedMeasuredContactSites
public import RKCert.ReviewedNative.SDIRK8TrueBilateralDonorGates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Profile GradedPathHeight.Decorations ShiftedWords Bilateral CubicReads FrontRead RearRead TwoSiteSquare
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

/-- The recovered values will be taken against the normalized scalar
jet, without inverting any of the individual row or output weights. -/
theorem ordinary_contacts (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {B : K} (law : Scale A g B) :
    Contacts (Fjet (scalar g) g (nodes A F.five)) g B (shift A g) 1 (D2 A) F.z F.u F.v F.two F.three := by
  have pay:=scaled_four_front (paid o g) g (nodes A F.five)
  rw [early_exact] at pay
  apply Contacts.lift _ pay
  let h:=shift A g
  let Y:=ordinaryY A g
  obtain ⟨src,pair,sn⟩:=F.true_opening o w lo nz hd short
  let W:=(forwardProfile short).front_window src pair sn.1 sn.2.1
  obtain ⟨hz,hu,hv,_,_⟩:=true_twin_opening short src pair F.distinct sn.1 sn.2.1
  obtain ⟨_,du,dv⟩:=window_scale W nz law hz hu hv
  have yz : Y F.z=0:=W.at0 _
  have yu : Y F.u=0:=by change hop A g (shift A g) F.u=0;rw [W.left,hz,mul_zero]
  have yv : Y F.v=0:=by change hop A g (shift A g) F.v=0;rw [W.right,hz,mul_zero]
  have defn (i) : D2 A i=kappa g (h i)*(1:Fin (s+1)→K) i+2*Y i:=by
    change D2 A i=(g^2+2*g*shift A g i-(shift A g i)^2)*1+2*(edgeMatrix A g *ᵥ shift A g) i
    linear_combination shifted_defect A g i
  have poly {i} (v : D2 A i=B) (y : Y i=0) : donor g B (h i)=0:=by
    have d:=defn i
    rw [v,y,mul_zero] at d
    unfold donor
    unfold kappa at d
    change B=(g^2+2*g*h i-h i^2)*1+0 at d
    linear_combination d
  have ne : F.two≠F.three:=by
    intro eq
    have a:=F.at2.2.1
    have v:=F.at3.2.1
    rw [eq] at a
    omega
  exact measured_contacts ne (fun _ v=>early_support F v) defn hz (poly du yu) (poly dv yv) yz yu yv

/-- Literal signed side, with seed b, not a quotient by b, and valid
at a zero upper opening as well. -/
theorem signed_contacts (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    Contacts (Rjet (scalar g) g (nodes A F.two)) g (upperBeta F) (rearShift A g) b
      (signedSecond A b) F.t F.p F.q F.five F.four := by
  have pay:=scaled_four_rear (paid o g) g (nodes A F.two)
  rw [late_exact] at pay
  apply Contacts.lift _ pay
  let Y:=signedY A b g
  have all:=cover_full o w lo nz hd F.D
  have W:=twin_graph_window o w lo nz hd F.sink F.at6 F.at5.2.1
  have yt : Y F.t=0:=W.at0 _
  have yp : Y F.p=0:=by change reverseStep A g (reverseStep A g b) F.p=0;rw [W.left,W.at0,mul_zero]
  have yq : Y F.q=0:=by change reverseStep A g (reverseStep A g b) F.q=0;rw [W.right,W.at0,mul_zero]
  obtain ⟨hz,hu,hv⟩:=signed_donors F o w lo nz hd
  have ne : F.five≠F.four:=by
    intro eq
    have a:=F.at5.2.1
    have v:=F.at4.2.1
    rw [eq] at a
    omega
  have first:=actual_first_signed o w lo g nz hd
  have defn (i) : signedSecond A b i=kappa g (rearShift A g i)*b i+2*Y i:=by
    have eq:=second_recenter A b g i first
    rw [←first] at eq
    exact eq.trans (add_comm _ _)
  exact measured_contacts ne (fun _ v=>late_support F all v) defn hz hu hv yt yp yq

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
