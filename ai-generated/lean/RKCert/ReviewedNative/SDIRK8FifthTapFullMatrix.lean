module

public import RKCert.ReviewedNative.SDIRK8FifthTapModelJoin
public import RKCert.ReviewedNative.SDIRK8FourthTapOriginalRows
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The entire strict local matrix, expressed using just the two abscissa
increments, opening and regular clocks, and the two ordinary pencil entries.
No unresolved original row or stage weight occurs in the output. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
open CausalFour DepthNine.Frame FourthTaps
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {M : (I→K)→ₗ[K](I→K)} {p : Fin 10→I}

def openingAdj (g t : K) := 2*t*slope (t/g)/feed (t/g)

def fourthPair (g t h : K) : K×K :=
  let v:=t/g
  let a:=openingAdj g t
  let d:=divisor g v t h a
  (-secondMinor t h a*forcing g v h/(t*d),firstMinor t h*forcing g v h/(t*d))

def solvedMatrix (g t h y diff r w : K) : Matrix (Fin 5) (Fin 5) K :=
  let a:=openingAdj g t
  let v:=fourthPair g t h
  let d:=fifthFromLower g t h y diff r w v.1 v.2
  Matrix.of ![![0,0,0,0,0],![t,0,0,0,0],![2*t-a,a,0,0,0],![h-v.1-v.2,v.1,v.2,0,0],![d 0,d 1,d 2,d 3,0]]

theorem matrix_from_rows (T : Chain M p) (z : I→K) (g t h y diff r w : K)
    (early : TapReads T.window z g t) (mid : FourthReads T.window z g t h)
    (late : ![T.prefixMatrix z 4 0,T.prefixMatrix z 4 1,T.prefixMatrix z 4 2,T.prefixMatrix z 4 3]=
      fifthFromLower g t h y diff r w (T.prefixMatrix z 3 1) (T.prefixMatrix z 3 2)) :
    T.prefixMatrix z=solvedMatrix g t h y diff r w:=by
  let N:=T.prefixMatrix z
  let a:=openingAdj g t
  let v:=fourthPair g t h
  let d:=fifthFromLower g t h y diff r w v.1 v.2
  obtain ⟨_,_,_,_,_,a₁,a₂,a₃⟩:=early
  obtain ⟨_,_,b₀,b₁,b₂⟩:=mid
  have e₁ : N 1 0=t:=a₁
  have e₂ : N 2 1=a:=a₂
  have e₃ : N 2 0=2*t-a:=a₃
  have f₀ : N 3 0=h-v.1-v.2:=b₀
  have f₁ : N 3 1=v.1:=b₁
  have f₂ : N 3 2=v.2:=b₂
  change ![N 4 0,N 4 1,N 4 2,N 4 3]=fifthFromLower g t h y diff r w (N 3 1) (N 3 2) at late
  rw [f₁,f₂] at late
  have g₀ : N 4 0=d 0:=congrFun late 0
  have g₁ : N 4 1=d 1:=congrFun late 1
  have g₂ : N 4 2=d 2:=congrFun late 2
  have g₃ : N 4 3=d 3:=congrFun late 3
  ext i j
  fin_cases i <;> fin_cases j
  all_goals first | exact T.prefix_dead z (by decide) | exact e₁ | exact e₂ | exact e₃ | exact f₀ | exact f₁ | exact f₂ | exact g₀ | exact g₁ | exact g₂ | exact g₃

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
