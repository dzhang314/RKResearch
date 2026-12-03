module

public import RKCert.ReviewedNative.SDIRK8CentralSymmetry2
public import RKCert.ReviewedNative.SDIRK8CentralSymmetry3
public import RKCert.ReviewedNative.SDIRK8CentralTwoRealization
public import RKCert.ReviewedNative.SDIRK8CentralOuterProducts

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open GradedPathHeight ShiftedWords Accelerated LostHead QuadraticKernel
variable {K : Type*} [Field K] [CharZero K]

def headL (g x : K) := hor4 x (values g L)

structure System (g x y : K) : Prop where
  head_x : headL g x=0
  head_y : headL g y=0
  middle_two : phi2 g (x+y) (x*y)=0
  middle_three : phi3 g (x+y) (x*y)=0

theorem fifth_clock_value (g t : K) (ng : g≠0) (h : Accelerated.oneRead g t (strictN g 5)=0) :
    headL g (t/g)=0 := by
  have s:=tall5 g (t/g)
  rw [mul_div_cancel₀ _ ng] at s
  change 80640*scan (strictN g 5) (seed g t []) 0=g^3*W5 g (t/g) at s
  rw [←read_scan,h,mul_zero] at s
  have z:=(mul_eq_zero.mp s.symm).resolve_left (pow_ne_zero 3 ng)
  rw [primitiveL] at z
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem specialize_four {g t u : K} (ng : g≠0) (f : FourZeros g t u) : System g (t/g) (u/g) := by
  have two:=two_model g (t/g) (u/g)
  rw [mul_div_cancel₀ _ ng,mul_div_cancel₀ _ ng,f.two,mul_zero,symmetric2] at two
  have three:=scalar_model g (t/g) (u/g)
  rw [mul_div_cancel₀ _ ng,mul_div_cancel₀ _ ng] at three
  change 40320*trace g t u (strictN g 3)=_ at three
  rw [f.three,mul_zero,symmetric3] at three
  exact ⟨fifth_clock_value g t ng f.front,fifth_clock_value g u ng f.rear,
    (mul_eq_zero.mp two.symm).resolve_left (pow_ne_zero 6 ng),
    (mul_eq_zero.mp three.symm).resolve_left (pow_ne_zero 6 ng)⟩

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem central_scalar_system (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4)
    (lost : middleEntry F=0) : System g (F.leftShift/g) (F.rightShift/g) :=
  specialize_four ng (cancelled_words F o lo ng hd D at4 lost)

end RKResearch.Certified.Graded.DepthEight.CentralPower
