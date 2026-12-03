module

public import RKCert.ReviewedNative.GradedAffineJetReads
public import RKCert.ReviewedNative.SDIRK8PhaseQuadraticNorm
public import RKCert.ReviewedNative.QuadraticPackedRead
public import RKCert.ReviewedNative.TwoSiteGateCoefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open QuadraticPackedRead IntegerPolyRootReplay AffineJet Square Phases TwoSiteSquare
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals

inductive Case where | seven | twentyEight deriving DecidableEq

def poly : Case→ZP | .seven=>d7 | .twentyEight=>d28
def law : Case→Law
  | .seven=>⟨479676,scale (-1) m7.a,scale (-1) m7.b,by decide⟩
  | .twentyEight=>⟨1,[],[],by decide⟩
def G : Form:=castP [0,1]
def U : Form:=castP [1]
def half : Form:=atom 1 [1] []
def X : Case→Form
  | .seven=>atom 0 [] [1]
  | .twentyEight=>atom 2157084984149 clock28N []
def Y : Case→Form
  | .seven=>minus (X .seven) (atom 239837 shift7N [])
  | .twentyEight=>minus U (X .twentyEight)
def H (c : Case) (rev : Bool) : Form:=
  if rev then minus (minus U G) (Y c) else minus (X c) G
def J (c : Case) (rev : Bool) : Form:=QuadraticPackedRead.prod (law c) half (smul 3 (H c rev))
def knob (c : Case) (rev : Bool) : Form:=if rev then X c else Y c
def moment (c : Case) (rev : Bool) (i : Id) : Form:=
  plus (QuadraticPackedRead.prod (law c) (minus U (knob c rev)) (castP (jetCo rev 0 i)))
    (QuadraticPackedRead.prod (law c) (knob c rev) (castP (jetCo rev 1 i)))

structure Data (K : Type*) where
  g : K
  h : K
  j : K
  T : Jet K

variable {K : Type*} [Field K] [CharZero K]
def actual (rev : Bool) (g x y : K) : Data K:=
  let h:=if rev then 1-g-y else x-g
  ⟨g,h,3*h/2,if rev then Rjet (scalar g) g x else Fjet (scalar g) g y⟩
def chart (c : Case) (rev : Bool) (g z : K) : Data K:=actual rev g (val (X c) g z) (val (Y c) g z)

structure Point (c : Case) (g z : K) : Prop where
  base : eval (poly c) g=0
  upper : holds (law c) g z

theorem seven_point {g x y : K} (base : eval d7 g=0) (a : Seven g x y) :
    Point .seven g x ∧ val (X .seven) g x=x ∧ val (Y .seven) g x=y := by
  have q:=(seven_roots a).1
  have Xv : val (X .seven) g x=x:=by simp [X,val,atom,IntegerPolyRootReplay.Packing.read,eval]
  refine ⟨⟨base,?_⟩,Xv,?_⟩
  · change (m7.n:K)*x^2+eval m7.a g*x+eval m7.b g=0 at q
    change (479676:K)*x^2=eval (scale (-1) m7.a) g*x+eval (scale (-1) m7.b) g
    have nn : (m7.n:K)=479676:=by norm_num [m7,product7D]
    rw [nn] at q
    rw [eval_scale,eval_scale]
    push_cast
    linear_combination q
  · rw [Y,minus_val,Xv]
    have u:=a.1
    simp only [ratio,shift7D,Int.cast_ofNat] at u
    change x-(eval shift7N g+x*0)/(239838:K)=y
    rw [mul_zero,add_zero,←u]
    ring

theorem twenty_eight_point {g x y : K} (base : eval d28 g=0) (a : TwentyEight g x y) :
    Point .twentyEight g 0 ∧ val (X .twentyEight) g 0=x ∧ val (Y .twentyEight) g 0=y := by
  have Xv : val (X .twentyEight) g 0=x:=by
    change (eval clock28N g+0*0)/(2157084984150:K)=x
    simpa only [ratio,clock28D,Int.cast_ofNat,zero_mul,add_zero] using a.1.symm
  refine ⟨⟨base,by simp [holds,law,eval]⟩,Xv,?_⟩
  rw [Y,minus_val,U,castP_val,Xv]
  have eq:=a.2
  simp only [eval,mul_zero,add_zero,Int.cast_one]
  linear_combination -eq

omit [CharZero K] in
theorem g_val (g z : K) : val G g z=g:=by simp [G,castP_val,eval]
omit [CharZero K] in
theorem u_val (g z : K) : val U g z=1:=by simp [U,castP_val,eval]
theorem h_val (c : Case) (r : Bool) (g z : K) : val (H c r) g z=(chart c r g z).h:=by
  cases r <;> simp [H,chart,actual,minus_val,g_val,u_val]
theorem j_val (c : Case) (r : Bool) (g z : K) (p : Point c g z) : val (J c r) g z=(chart c r g z).j:=by
  rw [J,prod_val _ _ _ _ _ p.upper,smul_val,h_val]
  have hv : val half g z=(1:K)/2:=by simp [half,val,atom,IntegerPolyRootReplay.Packing.read,eval]
  rw [hv]
  change _=3*(chart c r g z).h/2
  push_cast
  ring

theorem moment_val (c : Case) (r : Bool) (g z : K) (p : Point c g z) (i : Id) :
    val (moment c r i) g z=AffineJet.sample (chart c r g z).T i:=by
  simp only [moment,plus_val,prod_val _ _ _ _ _ p.upper,minus_val,u_val,castP_val]
  cases r with
  | false => exact (F_interpolate g (val (Y c) g z) i).symm
  | true => exact (R_interpolate g (val (X c) g z) i).symm

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
