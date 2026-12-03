module

public import RKCert.ReviewedNative.SDIRK8DelayedSegreFactor
public import RKCert.ReviewedNative.SDIRK8BilateralCover

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Bank
open SmallProjectiveCubicCut IntegerPolyRootReplay Bilateral ShiftedWords GradedPathHeight
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] [CharZero K]
variable {A : Matrix I I K} {b : I→K}

/-- Source-independent version: four consecutive singleton sites and
only the later clock mean suffice. There is no support or graph-rank
assumption outside the given rising cover and two explicit scalar guards. -/
theorem two_factors_at_fixed_sites (o : HasOrder 8 A b) (g : K) (nz : g≠0) (tall : L g≠0)
    (D : Profile (edgeMatrix A g) b 7) {i j k l : I} (a : D.Alone 2 i) (b0 : D.Alone 3 j)
    (c : D.Alone 4 k) (d : D.Alone 5 l) (mean : 2*(1-g-nodes A k)=3*(1-g-nodes A l)) :
    eval d7 g=0 ∨ eval d28 g=0 := by
  let x:=nodes A i
  let y:=nodes A l
  have h : nodes A k=(3*y+g-1)/2:=by
    apply (eq_div_iff (by norm_num : (2:K)≠0)).mpr
    change nodes A k*2=3*nodes A l+g-1
    linear_combination -mean
  have e:=(five_rows_at_cuts o g D (by decide) (by decide) (by decide) a b0 c d).ac
  rw [h] at e
  have v : raw0.value g x y=0:=by
    have p:=congrArg Sheet.ac (eval_leaves g 2 3 4 5)
    rw [PackedCuts.material2345] at p
    have t : onBi (fun u:ZP=>eval u g) PackedCuts.s2345.ac=matrixBi (bil g 2 4):=p
    rw [raw0,eval_ac,t,← (bil_hom g 2 4).coefficients]
    exact mul_eq_zero_of_right _ (by simpa only [covariance,mask0_0,mask2_4,mask2_0,mask0_4,bil] using e)
  apply only_two g nz tall
  rw [←exact82]
  exact Segre.gate_zero _ _ _ x y ((row_covariance g x y).trans v)
    ((row_identity g x y).trans (two_original_delays o g D a b0 c d false))
    ((row_clock g x y).trans (two_original_delays o g D a b0 c d true))

/-- Actual positive-width, order-eight strict common-diagonal endpoint
over every characteristic-zero field. Depth eight and beyond are not
restricted by these two diagonal factors. -/
theorem depth_seven_two_factors {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
    {b : Fin (s+1)→K} (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    eval d7 g=0 ∨ eval d28 g=0 := by
  obtain ⟨F⟩:=physical_frame o w low g nz hd short
  exact two_factors_at_fixed_sites o g nz (FiveFortyTwo.cover_seven o w F.D).2 F.D
    F.at2 F.at3 F.at4 F.at5 (F.reflected o w low nz hd)

end RKResearch.Certified.Graded.IntegralWord.Delayed.Bank
