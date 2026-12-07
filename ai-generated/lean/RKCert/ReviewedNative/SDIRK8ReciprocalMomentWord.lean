module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHeadAlgebra
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHead
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Direct reciprocal scaling of the actual integral signed words.
Only the archived signed two-slot head theorem is used, not the
large regular-cell or cofactor tables. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open IntegralWord SmallProjectiveCubicCut

theorem massMoment_archive (j : ℕ) (h : j≤7) :
    massMoment j=IntegralWord.mass (j+1) := by
  have hs : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7:=by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

variable {R : Type*} [CommRing R]

def hopCount : List (Option (Pair R))→ℕ
  | []=>0
  | none::w=>hopCount w+1
  | some _::w=>hopCount w

def reciprocalApply (x : R) : List (Option (Pair R))→(ℕ→R)→ℕ→R
  | [],f,j=>f j
  | none::w,f,j=>x*reciprocalApply x w f (j+1)-reciprocalApply x w f j
  | some p::w,f,j=>(j+1:ℕ)*p.z*reciprocalApply x w f (j+1)-
      p.x*reciprocalApply x w f j

theorem signed_prefix_hop (g v : R) (w : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (none::w) j=
      signedArchiveFlow g v w (j+1)-g*signedArchiveFlow g v w j := by
  simp only [signedArchiveFlow,List.cons_append,flow]
  ring

theorem signed_prefix_mark (g v : R) (p : Pair R) (w : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (some p::w) j=
      (j+1:ℕ)*p.z*signedArchiveFlow g v w (j+1)-p.x*signedArchiveFlow g v w j := by
  simp only [signedArchiveFlow,List.cons_append,flow]
  ring

theorem reciprocal_signed_head (g x v : R) (hx : x*g=1)
    (j : ℕ) (budget : j+2≤7) :
    x^2*signedArchiveFlow g v [] j=(signedHead x v).eval j := by
  rw [signed_archive_head_basis g v j budget]
  unfold signedHead Head4.eval
  rw [massMoment_archive j (by omega),
    massMoment_archive (j+1) (by omega),
    massMoment_archive (j+2) budget]
  have h2 : x^2*g^2=1:=by rw [←mul_pow,hx,one_pow]
  linear_combination (2*v^2*(v-1)*(IntegralWord.mass (j+1):R))*h2-
    (2*x*v*(2*v-1)*(v-2)*(IntegralWord.mass (j+2):R))*hx

/-- Every strict prefix hop contributes exactly one reciprocal power;
the two rear-head slots contribute two. Marks keep their literal
homogeneous coordinates. -/
theorem reciprocal_signed_word (g x v : R) (hx : x*g=1)
    (w : List (Option (Pair R))) (j : ℕ) (budget : j+w.length+2≤7) :
    x^(hopCount w+2)*signedArchiveFlow g v w j=
      reciprocalApply x w (signedHead x v).eval j := by
  induction w generalizing j with
  | nil=>
    simpa only [hopCount,Nat.zero_add,reciprocalApply] using
      reciprocal_signed_head g x v hx j (by simpa only [List.length_nil,Nat.add_zero] using budget)
  | cons o w ih=>
    have b0 : j+w.length+2≤7:=by simp only [List.length_cons] at budget;omega
    have b1 : (j+1)+w.length+2≤7:=by simp only [List.length_cons] at budget;omega
    have h0:=ih j b0
    have h1:=ih (j+1) b1
    cases o with
    | none=>
      simp only [hopCount,reciprocalApply,signed_prefix_hop]
      rw [show hopCount w+1+2=(hopCount w+2)+1 by omega,pow_succ,←h1,←h0]
      linear_combination -(x^(hopCount w+2)*signedArchiveFlow g v w j)*hx
    | some p=>
      simp only [hopCount,reciprocalApply,signed_prefix_mark]
      rw [←h1,←h0]
      ring

/-- This is the two literal front slots only. Unlike ArchiveCells,
it does not import or assume any cell-table identity. -/
def balancedMomentFlow (g u v : R) (w : List (Option (Pair R))) :=
  (2*(3*u-2))*signedArchiveFlow g v ([none,some ⟨g*(1+u),1⟩]++w) 0-
    (2*(4*u-(1+2*u-u^2)*(2-u)))*signedArchiveFlow g v ([none,none]++w) 0

theorem balanced_moment_divided_head (g u v : R) (w : List (Option (Pair R))) :
    balancedMomentFlow g u v w=
      2*g^2*u^2*(u-1)*signedArchiveFlow g v w 0-
      2*g*u*(2*u-1)*(u-2)*signedArchiveFlow g v w 1+
      2*(u-1)^2*(u-2)*signedArchiveFlow g v w 2 := by
  norm_num [balancedMomentFlow,signed_prefix_hop,signed_prefix_mark]
  ring

def leftEval (l : Head4 R) (f : ℕ→R) : R :=
  l.h0*f 0+l.h1*f 1+l.h2*f 2+l.h3*f 3

theorem balanced_reciprocal (g x u v : R) (hx : x*g=1)
    (w : List (Option (Pair R))) (budget : w.length≤3) :
    x^(hopCount w+4)*balancedMomentFlow g u v w=
      leftEval (signedHead x u) (reciprocalApply x w (signedHead x v).eval) := by
  have h0:=reciprocal_signed_word g x v hx w 0 (by omega)
  have h1:=reciprocal_signed_word g x v hx w 1 (by omega)
  have h2:=reciprocal_signed_word g x v hx w 2 (by omega)
  have sq : x^2*g^2=1:=by rw [←mul_pow,hx,one_pow]
  rw [balanced_moment_divided_head,show hopCount w+4=(hopCount w+2)+2 by omega,pow_add]
  simp only [leftEval,signedHead,zero_mul,add_zero]
  simp only [signedHead] at h0 h1 h2
  rw [←h0,←h1,←h2]
  linear_combination (x^(hopCount w+2)*2*u^2*(u-1)*signedArchiveFlow g v w 0)*sq-
    (x^(hopCount w+2)*2*x*u*(2*u-1)*(u-2)*signedArchiveFlow g v w 1)*hx

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
