module

public import RKCert.ReviewedNative.GradedDelayedTwoCuts
public import RKCert.ReviewedNative.GradedIntegralWordHoles

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed
open SmallProjectiveCubicCut GradedPathHeight.Wedges
variable {K : Type*} [Field K]

/-- Interpolation at the two finite mark values needs no division.
The negative identity is the coefficient of the displaced clock. -/
theorem one_clock (g x : K) (a t : List (Option K)) :
    scalar g (a++some x::t)=(1-x)*scalar g (a++some 0::t)+x*scalar g (a++some 1::t) := by
  have F:=mark_hom g (a.map affine) (t.map affine) 0
  have px:=F ⟨x,1⟩
  have p0':=F ⟨0,1⟩
  have p1':=F ⟨1,1⟩
  dsimp only at px p0' p1'
  simp only [scalar,List.map_append,List.map_cons,affine]
  linear_combination px-(1-x)*p0'-x*p1'

theorem early_affine (g x : K) (t : List (Option K)) :
    scalar g (from2 x++t)=(1-x)*scalar g (from2 0++t)+x*scalar g (from2 1++t) :=
  one_clock g x [none,none] t

theorem late_affine (g y : K) (a : List (Option K)) :
    scalar g (a++from5 y)=(1-y)*scalar g (a++from5 0)+y*scalar g (a++from5 1) :=
  one_clock g y a [none,none]

theorem delayed_first_affine (g x y : K) (m : Bool) : delayed (scalar g) x y m=
    (1-x)*delayed (scalar g) 0 y m+x*delayed (scalar g) 1 y m := by
  have e (t : List (Option K)) :
      scalar g ((from2 x++insert m)++t)=(1-x)*scalar g ((from2 0++insert m)++t)+x*scalar g ((from2 1++insert m)++t):=by
    simpa only [List.append_assoc] using early_affine g x (insert m++t)
  unfold delayed
  rw [early_affine g x run4,e (from5 y),e run3]
  unfold form
  ring

theorem delayed_second_affine (g x y : K) (m : Bool) : delayed (scalar g) x y m=
    (1-y)*delayed (scalar g) x 0 m+y*delayed (scalar g) x 1 m := by
  unfold delayed
  rw [late_affine g y run4,late_affine g y (from2 x++insert m),late_affine g y (run3++insert m)]
  unfold form
  ring

def corners (r00 r10 r01 r11 : K) : Bi K:=⟨r00,r10-r00,r01-r00,r11-r10-r01+r00⟩

theorem true_corners (g x y : K) (m : Bool) :
    (corners (delayed (scalar g) 0 0 m) (delayed (scalar g) 1 0 m)
      (delayed (scalar g) 0 1 m) (delayed (scalar g) 1 1 m)).eval ⟨x,1⟩ ⟨y,1⟩=
        delayed (scalar g) x y m := by
  conv_rhs => rw [delayed_first_affine g x y m,delayed_second_affine g 0 y m,delayed_second_affine g 1 y m]
  unfold corners Bi.eval
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed
