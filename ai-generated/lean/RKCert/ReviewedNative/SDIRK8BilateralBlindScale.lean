module

public import RKCert.ReviewedNative.SDIRK8PhysicalMiddlePhases
public import RKCert.ReviewedNative.SDIRK8BilateralTrueOpening
public import RKCert.ReviewedNative.SDIRK8BilateralGuard7
public import RKCert.ReviewedNative.SDIRK8BilateralGuard28

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bank Bilateral
open IntegerPolyRootReplay CubicReads FrontRead RearRead MidpointFour
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

theorem frame_model (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    ∃ m : Model,Strong m g ∧ atQ m g (nodes A F.two)=0 ∧ atQ m g (1-nodes A F.five)=0 := by
  have inc:=frame_incident F o w low nz hd
  rcases two_factors_at_fixed_sites o g nz (FiveFortyTwo.cover_seven o w F.D).2 F.D
    F.at2 F.at3 F.at4 F.at5 (F.reflected o w low nz hd) with r|r
  · exact ⟨m7,strong7 r,seven_roots (at_seven inc r)⟩
  · exact ⟨m28,strong28 r,twenty_eight_roots (at_twenty_eight inc r)⟩

structure MiddleAvoid (g x z v y : K) : Prop where
  xg : x≠g
  zg : z≠g
  vg : v≠g
  yg : y≠g
  xr : x≠1-g
  zr : z≠1-g
  vr : v≠1-g
  yr : y≠1-g

theorem middle_avoids (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    MiddleAvoid g (nodes A F.two) (nodes A F.three) (nodes A F.four) (nodes A F.five) := by
  obtain ⟨m,ok,h,k⟩:=frame_model F o w low nz hd
  obtain ⟨p,q,r⟩:=site_guards ok h
  obtain ⟨a,b,c⟩:=site_guards ok k
  have f:=F.ordinary
  have t:=F.reflected o w low nz hd
  refine ⟨p,?_,?_,?_,q,?_,?_,?_⟩
  · intro eq; apply p; linear_combination (2/3)*eq-(1/3)*f
  · intro eq; apply c; linear_combination -t-2*eq
  · intro eq; apply b; linear_combination -eq
  · intro eq; apply r; linear_combination -f+2*eq
  · intro eq; apply a; linear_combination -(1/3)*t-(2/3)*eq
  · intro eq; apply a; linear_combination -eq

/-- A globally output-silent quadratic cannot have a nonzero opening
scale in either surviving layout. Use the true incoming height at the
actual second site, and the original sink as the non-Gaussian live row. -/
theorem blind_scale_zero (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (low : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) {B : K} (law : Scale A g B) : B=0 := by
  obtain ⟨m,ok,x,_⟩:=frame_model F o w low nz hd
  obtain ⟨src,first,second⟩:=F.true_opening o w low nz hd short
  have sink:=top_sink F.D (cover_full o w low nz hd F.D) F.sink.2.1
  obtain ⟨live,endclock⟩:=sink_data o w low g nz hd sink
  have ng : gauss (nodes A F.t)≠0:=endclock ▸ gauss_guard ok
  by_contra bad
  obtain ⟨_,_,_,_,h⟩:=blind_second_cubic o w low nz hd short live ng off src first F.distinct
    second.1 second.2.1 law bad
  apply cubic_guard ok x
  change (nodes A F.two-g*1)^3-6*g*(nodes A F.two-g*1)^2+3*g^2*(nodes A F.two-g*1)+4*g^3=0 at h
  simpa only [cubic,mul_one] using h

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
