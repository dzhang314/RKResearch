module

public import RKCert.ReviewedNative.SDIRK8MiddleKernelBezout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.QuadraticKernel
open ThreeCoordinateKernel
variable {K : Type*} [Field K] [CharZero K]

/-- The singular moment matrices are included: if all three signals
were zero, the initial live vector would force even a zero cross vector
to lie on the cubic, as well as making the determinant zero. -/
theorem response_live {g : K} (ng : g≠0) (x : K) : Live (signal g (profile g x)) := by
  let p:=profile g x
  by_contra bad
  have h0 : dot (row0 g) p=0:=by by_contra n;exact bad (Or.inl n)
  have h1 : dot (row1 g) p=0:=by by_contra n;exact bad (Or.inr (Or.inl n))
  have h2 : dot (row2 g) p=0:=by by_contra n;exact bad (Or.inr (Or.inr n))
  obtain ⟨z,line⟩:=cross_line _ _ _ (profile_live ng x) h0 h1
  have d : dot (row2 g) (cross (row0 g) (row1 g))=0:=by rw [line,dot_dilation,h2,mul_zero]
  have q : curve g (cross (row0 g) (row1 g))=0:=by
    rw [line,curve_dilation,show curve g p=0 from on_curve g x,mul_zero]
  rw [det_control] at d
  rw [polar_control] at q
  exact delta_polar_disjoint g ((mul_eq_zero.mp d).resolve_left (by norm_num))
    ((mul_eq_zero.mp q).resolve_left (by norm_num))

omit [CharZero K] in
theorem samples (g x : K) :
    let h:=signal g (profile g x)
    rawCubic g x 0=(-2)*h.c ∧ rawCubic g x 1=(2*g)*h.b ∧ rawCubic g x 2=(8*g^2)*h.a := by
  dsimp only
  constructor
  · change _* (2*g^2*0^2*(0-1))+_*(-2*g*0*(2*0-1)*(0-2))+_*((0-1)^2*(0-2))=_
    ring
  constructor
  · change _* (2*g^2*1^2*(1-1))+_*(-2*g*1*(2*1-1)*(1-2))+_*((1-1)^2*(1-2))=_
    ring
  · change _* (2*g^2*2^2*(2-1))+_*(-2*g*2*(2*2-1)*(2-2))+_*((2-1)^2*(2-2))=_
    ring

theorem not_identical {g : K} (ng : g≠0) (x : K) : ∃ y : K,rawCubic g x y≠0 := by
  have samp:=samples g x
  rcases response_live ng x with a|b|c
  · exact ⟨2,samp.2.2.trans_ne (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ng)) a)⟩
  · exact ⟨1,samp.2.1.trans_ne (mul_ne_zero (mul_ne_zero (by norm_num) ng) b)⟩
  · exact ⟨0,samp.1.trans_ne (mul_ne_zero (by norm_num) c)⟩

omit [CharZero K] in
theorem interchange (g x y : K) : rawCubic g x y=rawCubic g y x := by
  dsimp only [rawCubic,signal,row0,row1,row2,dot]
  ring

end RKResearch.Certified.Graded.DepthEight.QuadraticKernel
