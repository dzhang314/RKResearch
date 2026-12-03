module

public import RKCert.ReviewedNative.SDIRK8BlindPhysicalRatios

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bilateral Phases CubicReads FrontRead
open RearRead Square BlindMask FiveCardinal MomentWindow
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

/-- Given the scalar calibration alone, the raw donor equation
vanishes at *both* genuine donor shifts of the same original tableau.
No donor/fixed separation is postulated or used. -/
theorem true_two_products (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) {L : ProductFile K} (ok : FileValid L g (nodes A F.two) (nodes A F.five)) :
    rawCheck L g (nodes A F.two) (nodes A F.five) (rear A g F.p)=0 ∧
    rawCheck L g (nodes A F.two) (nodes A F.five) (2-rear A g F.p)=0 := by
  let x:=nodes A F.two
  let y:=nodes A F.five
  let X:=Xrear g y
  let Z:=Zrear g y
  let t:=rear A g F.p
  let v:=rear A g F.q
  have xx : X=rear A g F.five:=rfl
  have zz : Z=rear A g F.four:=true_Z F o w lo nz hd
  obtain ⟨v2,_,tn,vn,hs⟩:=true_rear_pair F o w lo nz hd
  have hv : v=2-t:=v2
  have ht : t=2-v:=by rw [hv];ring
  have pay : Paid X Z t v (mu F) (nu F) (theta F) (Wread g x) (VR g x) (Ksquare g x 0) (Ksquare g x 1):=by
    rw [xx,zz]
    exact actual_paid F o w lo nz hd short off
  obtain ⟨m1,m2⟩:=actual_ratios F o w lo nz hd short off ok
  have origin : fixedRead (VR g x) X Z t v .zero+lambda (Wread g x) (VR g x) X Z t v (L.ratio .first)=
      L.ratio .zero*fixedRead (Wread g x) X Z t v .zero:=by rw [hv];exact ok.origin t
  have ms:=fixed_ratios pay L.ratio ok.xlive ok.zlive tn vn m1 m2 origin
  have clocks (i : Site) : label X Z i=rear A g (stage F (atFixed i)):=by
    cases i with
    | zero=>exact hs.symm
    | first=>exact xx
    | second=>exact zz
  have qs (i : Site) : theta F (atFixed i)=fixedScale L g x y i*mu F (atFixed i):=by
    change b _*(lateR F _)^2=(donorU g x (label X Z i)*L.ratioInv i)*(b _*lateR F _)
    rw [clocks i,true_U F nz]
    exact multiply_ratio (ms i) (ok.units i)
  have product (i : Fin (s+1)) :
      (b i*(lateR F i)^2)*(b i*U F i)=donorU g x (rear A g i)*(b i*lateR F i)^2:=by
    rw [true_U F nz]
    ring
  have pair:=both_original_donors pay (fixedScale L g x y) L.denInv (donorU g x) m1 qs ok.denominators
    (product F.p) (product F.q)
  change rawCheck L g x y t=0 ∧ rawCheck L g x y (2-t)=0
  constructor
  · unfold rawCheck
    rw [←hv]
    exact pair.1
  · rw [←hv]
    unfold rawCheck
    rw [←ht]
    exact pair.2

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
