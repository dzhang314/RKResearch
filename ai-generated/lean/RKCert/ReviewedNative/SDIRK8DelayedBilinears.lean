module

public import RKCert.ReviewedNative.SDIRK8DelayedCorners0
public import RKCert.ReviewedNative.SDIRK8DelayedCorners1
public import RKCert.ReviewedNative.SDIRK8BilateralTensorRows

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Bank
open SmallProjectiveCubicCut IntegerPolyRootReplay Bilateral

def packCorners (a b c d : ZP) : Bi ZP:=⟨a,sub b a,sub c a,add (sub (sub d b) c) a⟩
def R0 : Bi ZP:=packCorners leaf000 leaf010 leaf001 leaf011
def R1 : Bi ZP:=packCorners leaf100 leaf110 leaf101 leaf111
def A0 : Bi ZP:=⟨raw0.c00,raw0.c10,raw0.c01,raw0.c11⟩

variable {K : Type*} [Field K]

theorem eval_corners (g : K) (a b c d : ZP) :
    onBi (fun p:ZP=>eval p g) (packCorners a b c d)=corners (eval a g) (eval b g) (eval c g) (eval d g) := by
  simp only [packCorners,onBi,corners,eval_sub,eval_add]

theorem row_identity (g x y : K) : (onBi (fun p:ZP=>eval p g) R0).eval ⟨x,1⟩ ⟨y,1⟩=delayed (scalar g) x y false := by
  rw [R0,eval_corners,pay000,pay010,pay001,pay011,true_corners]

theorem row_clock (g x y : K) : (onBi (fun p:ZP=>eval p g) R1).eval ⟨x,1⟩ ⟨y,1⟩=delayed (scalar g) x y true := by
  rw [R1,eval_corners,pay100,pay110,pay101,pay111,true_corners]

theorem row_covariance (g x y : K) : (onBi (fun p:ZP=>eval p g) A0).eval ⟨x,1⟩ ⟨y,1⟩=raw0.value g x y := by
  change eval raw0.c00 g*1*1+eval raw0.c10 g*x*1+eval raw0.c01 g*1*y+eval raw0.c11 g*x*y=
    eval raw0.c00 g+x*eval raw0.c10 g+y*eval raw0.c01 g+x*y*eval raw0.c11 g+
      x^2*0+x^2*y*0+y^2*0+x*y^2*0
  ring

end RKResearch.Certified.Graded.IntegralWord.Delayed.Bank
