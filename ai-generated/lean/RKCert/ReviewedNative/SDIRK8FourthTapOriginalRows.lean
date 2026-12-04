module

public import RKCert.ReviewedNative.SDIRK8FourthTapCofactors
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Obtain the fourth-row Cramer equations from the actual first three
order identities, in particular with original signed inputs. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FourthTaps
open CausalFour DepthNine.Frame
variable {I K : Type*} [Field K] [CharZero K]
variable {M : (I→K)→ₗ[K](I→K)} {i₀ i₁ i₂ i₃ : I}

def FourthReads (P : Window M i₀ i₁ i₂ i₃) (z : I→K) (g t y : K) : Prop :=
  let v:=t/g
  let a:=2*t*slope v/feed v
  let d:=divisor g v t y a
  let m₁:= -secondMinor t y a*forcing g v y/(t*d)
  let m₂:= firstMinor t y*forcing g v y/(t*d)
  z i₃≠0 ∧ d≠0 ∧ P.a30*z i₀/z i₃=y-m₁-m₂ ∧
    P.a31*z i₁/z i₃=m₁ ∧ P.a32*z i₂/z i₃=m₂

theorem read_fourth (P : Window M i₀ i₁ i₂ i₃) {g t : K} {h z : I→K}
    (ng : g≠0) (nt : t≠0) (next : P.a32≠0) (zero : h i₀=0) (one : h i₁=t)
    (two : h i₂=2*t) (laws : OpeningLaws M h z g t) (tap : TapReads P z g t)
    (gate : clockGate g (t/g) (h i₃+g)≠0) : FourthReads P z g t (h i₃) := by
  let v:=t/g
  let a:=2*t*slope v/feed v
  let y:=h i₃
  let x₀:=P.a30*z i₀
  let x₁:=P.a31*z i₁
  let x₂:=P.a32*z i₂
  let Y:=M (M z)
  have k : feed v≠0:=tap.2.2.1
  have z2 : z i₂≠0:=tap.2.1
  have za : P.a21*z i₁=a*z i₂:=(div_eq_iff z2).1 tap.2.2.2.2.2.2.1
  have adef : a*feed v=2*t*slope v:=div_mul_cancel₀ _ k
  have vt : v*g=t:=div_mul_cancel₀ _ ng
  have gb : rawBeta g t=g^2*beta v:=by rw [←vt];unfold rawBeta beta;ring
  have divlive : divisor g v t y a≠0:=by
    have e:=divisor_gate (y:=y) vt adef
    intro lost
    rw [lost,mul_zero] at e
    exact (mul_ne_zero nt gate) e.symm
  have y0 : Y i₀=0:=P.zero _
  have y1 : Y i₁=0:=by change M (M z) i₁=0;rw [P.one,P.zero,mul_zero]
  have y2 : Y i₂=t*a*z i₂:=by
    change M (M z) i₂=_
    rw [P.two,P.zero,mul_zero,zero_add,laws.seed,Pi.mul_apply,one]
    linear_combination t*za
  have y3 : Y i₃=t*x₁+2*t*x₂:=by
    change M (M z) i₃=_
    rw [P.three,laws.seed]
    simp only [Pi.mul_apply,zero,one,two]
    dsimp [x₁,x₂]
    ring
  have my : M Y i₃=t*a*x₂:=by
    rw [P.three,y0,y1,y2]
    dsimp [x₂]
    ring
  have zy : M (h*(h*z)) i₃=t^2*x₁+4*t^2*x₂:=by
    rw [P.three]
    simp only [Pi.mul_apply,zero,one,two]
    dsimp [x₁,x₂]
    ring
  have cu:=congrFun laws.cube i₃
  change 2*M (h*(h*z)) i₃=M Y i₃+y*Y i₃ at cu
  rw [zy,my,y3] at cu
  have cub : firstMinor t y*x₁+secondMinor t y a*x₂=0:=by
    apply (mul_eq_zero.mp (show t*(firstMinor t y*x₁+secondMinor t y a*x₂)=0 by
      unfold firstMinor secondMinor
      linear_combination cu)).resolve_left nt
  have sum : x₀+x₁+x₂=y*z i₃:=by
    have ep:=(P.three z).symm.trans (congrFun laws.seed i₃)
    change P.a30*z i₀+P.a31*z i₁+P.a32*z i₂=h i₃*z i₃ at ep
    dsimp [x₀,x₁,x₂,y]
    linear_combination ep
  have rd (i : I) : rawDefect M h z g i=(g^2+2*g*h i-(h i)^2)*z i+2*Y i:=by
    change g^2*z i+2*g*(h i*z i)+2*Y i-h i*(h i*z i)=_
    ring
  have line:=congrFun laws.line i₃
  change g^2*(y*rawDefect M h z g i₃)=rawBeta g t*M (rawDefect M h z g) i₃ at line
  rw [gb,P.three,rd i₃,rd i₀,rd i₁,rd i₂,y0,y1,y2,y3,zero,one,two] at line
  have dl : y*((g^2+2*g*y-y^2)*z i₃+2*(t*x₁+2*t*x₂))=
      beta v*(g^2*x₀+(g^2+2*g*t-t^2)*x₁+(g^2+4*g*t-4*t^2+2*t*a)*x₂):=by
    apply mul_left_cancel₀ (pow_ne_zero 2 ng)
    dsimp [x₀,x₁,x₂,y] at line ⊢
    linear_combination line
  have lin : t*(firstLine g v t y*x₁+secondLine g v t y a*x₂)=forcing g v y*z i₃:=by
    unfold firstLine secondLine forcing
    linear_combination dl+beta v*g^2*sum
  obtain ⟨nz,r₀,r₁,r₂⟩:=cofactor_solve nt (mul_ne_zero next z2) divlive sum cub lin
  exact ⟨nz,divlive,r₀,r₁,r₂⟩

end RKResearch.Certified.Graded.DelayedRatio.FourthTaps
