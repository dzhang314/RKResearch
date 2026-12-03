module

public import RKCert.ReviewedNative.GradedLocalTrilinearRead
public import RKCert.ReviewedNative.GradedIntegralCutCircuit
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode
public import RKCert.ReviewedNative.SDIRK8CutTargetFactors

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.LocalRead
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing

structure ClockValue where
  num : ZP
  den : ℤ

structure Axis where
  fresh : Bool
  target : ClockValue

variable {K : Type*} [Field K]

def ClockValue.fits (v : ClockValue) (g x : K) := (v.den:K)*x=eval v.num g
def Axis.paid (v : Axis) (g x : K) := if v.fresh then True else v.target.fits g x
def Axis.next (v : Axis) (g x : K) := if v.fresh then v.target.fits g x else False

def atomZ (a : ℤ) : Expr := .atom [a]

def Axis.u (v : Axis) (b : Bool) : Pair Expr :=
  if v.fresh then if b then ⟨Circuit.so,Circuit.sz⟩ else ⟨Circuit.sz,Circuit.so⟩
  else if b then ⟨Circuit.sz,Circuit.sz⟩ else ⟨.atom v.target.num,atomZ v.target.den⟩
def Axis.v (v : Axis) (b : Bool) : Expr :=
  if v.fresh then if b then atomZ v.target.den else .coeff (-1) (.atom v.target.num)
  else if b then Circuit.sz else Circuit.so
def Axis.oldScale (v : Axis) : ℤ := if v.fresh then 1 else v.target.den
def Axis.newScale (v : Axis) : ℤ := if v.fresh then v.target.den else 1

theorem original_axis (v : Axis) (g x : K) (paid : v.paid g x) :
    mpair x (onPair (Packing.read g) (v.u false)) (onPair (Packing.read g) (v.u true))=
      scaled (v.oldScale:K) ⟨x,1⟩ := by
  obtain ⟨fresh,q⟩:=v
  cases fresh with
  | false =>
    change (q.den:K)*x=eval q.num g at paid
    simp [onPair,mpair,scaled,mix,Axis.u,Axis.oldScale,atomZ,Circuit.sz,Packing.read,eval,paid]
  | true =>
    simp [onPair,mpair,scaled,mix,Axis.u,Axis.oldScale,Circuit.sz,Circuit.so,Packing.read,eval]

theorem next_axis (v : Axis) (g x : K) :
    mix x (Packing.read g (v.v false)) (Packing.read g (v.v true))=0 ↔ v.next g x := by
  obtain ⟨fresh,q⟩:=v
  cases fresh with
  | false => simp [mix,Axis.v,Axis.next,Circuit.sz,Circuit.so,Packing.read,eval]
  | true =>
    simp only [mix,Axis.v,Axis.next,ite_true,ite_false,Bool.false_eq_true,atomZ,
      Packing.read,eval,mul_zero,add_zero,Int.cast_neg,Int.cast_one,neg_one_mul,ClockValue.fits]
    rw [mul_comm x,neg_add_eq_zero]
    exact eq_comm

end RKResearch.Certified.Graded.IntegralWord.LocalRead
