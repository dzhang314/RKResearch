module

public import RKCert.ReviewedNative.SDIRK8BilateralCover
public import RKCert.ReviewedNative.SDIRK8BilateralNinthData

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Bilateral.Ninth
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing RKCert.Portable.SDIRK8DepthSevenRealDiagonals
open GradedPathHeight ShiftedWords FiveFortyTwo
variable {K : Type*} [Field K] [CharZero K]

/-- At the ninth factor the actual first bilinear equation splits into
two lines.  We keep both, including their intersection. -/
theorem split_lines (g x y : K) (root : eval d9 g=0) (eq : raw0.value g x y=0) :
    6*x=eval h g ∨ 6*y=eval k g := by
  have a:=read_eq_zero_of_decoded g root split00
  have b:=read_eq_zero_of_decoded g root split10
  have c:=read_eq_zero_of_decoded g root split01
  simp only [Packing.read] at a b c
  push_cast at a b c
  have live : eval raw0.c11 g≠0:=certified_nonzero _ _ _ _ g (by decide) root unitPivot
  change eval raw0.c00 g+x*eval raw0.c10 g+y*eval raw0.c01 g+x*y*eval raw0.c11 g+
    x^2*0+x^2*y*0+y^2*0+x*y^2*0=0 at eq
  have e : eval raw0.c11 g*((6*x-eval h g)*(6*y-eval k g))=0:=by
    linear_combination 36*eq-a-6*x*b-6*y*c
  rcases mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left live) with z|z
  · exact Or.inl (sub_eq_zero.mp z)
  · exact Or.inr (sub_eq_zero.mp z)

/-- The two true trilinear rows restrict to inconsistent affine
equations on each of the two original-field lines; no limit or
assumption about a leading coefficient in the other clock is used. -/
theorem no_bilateral_ninth (g x y : K) (h0 : raw0.value g x y=0)
    (h3 : raw3.value g x y=0) (h4 : raw4.value g x y=0) : eval d9 g≠0 := by
  intro root
  rcases split_lines g x y root h0 with left|right
  · let e:=fixFirst h raw3
    let f:=fixFirst h raw4
    have p:=grid_fixed_first h raw3 g x y left
    have q:=grid_fixed_first h raw4 g x y left
    rw [h3,mul_zero] at p
    rw [h4,mul_zero] at q
    exact certified_nonzero (cross e f) invFirst d9 denFirst g (by decide) root unitFirst
      (cross_zero e f g y (read_eq_zero_of_decoded g root first3)
        (read_eq_zero_of_decoded g root first4) p.symm q.symm)
  · let e:=fixSecond k raw3
    let f:=fixSecond k raw4
    have p:=grid_fixed_second k raw3 g x y right
    have q:=grid_fixed_second k raw4 g x y right
    rw [h3,mul_zero] at p
    rw [h4,mul_zero] at q
    exact certified_nonzero (cross e f) invSecond d9 denSecond g (by decide) root unitSecond
      (cross_zero e f g x (read_eq_zero_of_decoded g root second3)
        (read_eq_zero_of_decoded g root second4) p.symm q.symm)

/-- Necessary for a true tableau at width at most ten and depth seven.
All four residual polynomials are over the original integers. -/
theorem four_diagonal_factors {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}
    (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular) (g : K) (nz : g≠0)
    (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) :
    eval d5 g=0 ∨ eval d7 g=0 ∨ eval d17 g=0 ∨ eval d28 g=0 := by
  obtain ⟨F⟩:=physical_frame o w low g nz hd short
  have cuts:=F.mean_cuts o w low nz hd
  obtain ⟨a,c,d⟩:=tensor_rows _ _ _ cuts
  exact (regional_five _ _ _ nz (cover_seven o w F.D).2 cuts).resolve_left
    (no_bilateral_ninth _ _ _ a c d)

end RKResearch.Certified.Graded.IntegralWord.Bilateral.Ninth
