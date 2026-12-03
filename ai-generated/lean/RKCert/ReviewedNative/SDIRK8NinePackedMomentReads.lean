module

public import RKCert.ReviewedNative.QuadraticPackedMomentForm
public import RKCert.ReviewedNative.SDIRK8BalancedFourDefect
import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite scalar models for the unpaid ninth read and the known opening
factors. These equalities contain no cancellation by a physical mass. -/
namespace RKResearch.Certified.QuadraticPackedRead
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Graded.DelayedRatio

def openForm (L : Law) (x : ℤ) (j : Fin 9) : Form:=
  smul (1+(j.val:ℤ)*x*(2-x)) (prod L (castP [0,1]) (castP [0,1]))

def integral (n : ℕ) : Form:=atom n [1] []

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem integral_val (n : ℕ) (g z : K) : val (integral n) g z=(1:K)/((n+1:ℕ):K) := by
  simp [integral,atom,val,Packing.read,eval]

theorem openForm_val (L : Law) (x : ℤ) (j : Fin 9) (g z : K) (law : holds L g z) :
    val (openForm L x j) g z=Factor g (g*(x:K)) j.val := by
  have gv : val (castP [0,1]) g z=g:=by simp [castP_val,eval]
  rw [openForm,smul_val,prod_val _ _ _ _ _ law,gv]
  unfold Factor
  push_cast
  ring

end RKResearch.Certified.QuadraticPackedRead
