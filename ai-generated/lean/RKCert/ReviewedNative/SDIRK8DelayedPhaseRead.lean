module

public import RKCert.ReviewedNative.SDIRK8DelayedPhaseData7
public import RKCert.ReviewedNative.SDIRK8DelayedPhaseData28

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
open SmallProjectiveCubicCut SmallProjectiveCubicCut.Combinations IntegerPolyRootReplay Bank
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

variable {K : Type*} [Field K] [CharZero K]

structure Incident (g x y : K) : Prop where
  a : obs g A0 x y=0
  b : obs g R0 x y=0
  c : obs g R1 x y=0

def ratio (g : K) (p : ZP) (n : ℤ) : K:=eval p g/(n:K)
def Seven (g x y : K) : Prop:=
  x-y=ratio g shift7N shift7D ∧ (x-1)*y=ratio g product7N product7D
def TwentyEight (g x y : K) : Prop:=
  x=ratio g clock28N clock28D ∧ x+y=1

private theorem target (g x y : K) {P : ZP} (w : Witness) (t : Bi ZP)
    {B slots : ℕ} (h : Incident g x y) (z : eval P g=0) (nz : w.n≠0)
    (chk : checks B slots P w A0 R0 R1 t=true) : obs g t x y=0 :=
  transferable g x y w A0 R0 R1 t z nz chk h.a h.b h.c

theorem at_seven {g x y : K} (i : Incident g x y) (rt : eval d7 g=0) : Seven g x y := by
  have e:=target g x y shift7W shift7T i rt (by decide) shift7Chk
  have f:=target g x y product7W product7T i rt (by decide) product7Chk
  simp only [obs,onBi,Bi.eval,shift7T,product7T,eval_scale,eval,Int.cast_neg,Int.cast_one,
    mul_one,mul_zero,add_zero,zero_mul,neg_one_mul] at e f
  constructor
  · apply (eq_div_iff (Int.cast_ne_zero.mpr (by decide : shift7D≠0))).mpr
    linear_combination e
  · apply (eq_div_iff (Int.cast_ne_zero.mpr (by decide : product7D≠0))).mpr
    linear_combination f

theorem at_twenty_eight {g x y : K} (i : Incident g x y) (rt : eval d28 g=0) : TwentyEight g x y := by
  have e:=target g x y clock28W clock28T i rt (by decide) clock28Chk
  have f:=target g x y sum28W sum28T i rt (by decide) sum28Chk
  simp only [obs,onBi,Bi.eval,clock28T,sum28T,sum28D,sum28N,eval_scale,eval,Int.cast_neg,Int.cast_one,
    mul_one,mul_zero,add_zero,zero_mul,neg_one_mul,one_mul] at e f
  constructor
  · apply (eq_div_iff (Int.cast_ne_zero.mpr (by decide : clock28D≠0))).mpr
    linear_combination e
  · linear_combination f

omit [CharZero K] in
/-- Any two candidate pairs agree or are interchanged by reflection;
this stays valid at a repeated root without presuming distinctness. -/
theorem seven_pair_options {g x y u v : K} (a : Seven g x y) (b : Seven g u v) :
    (x=u ∧ y=v) ∨ (x=1-v ∧ y=1-u) := by
  have s:=a.1.trans b.1.symm
  have p:=a.2.trans b.2.symm
  have z : (x-u)*(y+u-1)=0:=by linear_combination p+(u-1)*s
  rcases mul_eq_zero.mp z with j|j
  · left
    exact ⟨sub_eq_zero.mp j,by linear_combination j-s⟩
  · right
    exact ⟨by linear_combination j+s,by linear_combination j⟩

omit [CharZero K] in
theorem twenty_eight_pair_unique {g x y u v : K} (a : TwentyEight g x y) (b : TwentyEight g u v) :
    x=u ∧ y=v := by
  have h:=a.1.trans b.1.symm
  exact ⟨h,by linear_combination a.2-b.2-h⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.Phases
