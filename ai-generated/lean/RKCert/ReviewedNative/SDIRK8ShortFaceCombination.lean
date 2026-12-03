module

public import RKCert.ReviewedNative.SDIRK8LostCombinationRows
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open LostHead IntegerPolyRootReplay IntegerPolyRootReplay.Packing
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
theorem row_expansion (x : K) (m u h w : ℕ→K) :
    hor4 x m*hor9 x u+hor10 x h*hor3 x w=hor12 x (rowValue m u h w) := by
  simp only [hor4,hor9,hor10,hor3,hor12,rowValue,rowWith]
  ring

abbrev Seq := ℕ→ZP
def zeroSeq : Seq := fun _=>[]
def mixedExpr (m u h w f v : Seq) (i : ℕ) :=
  Expr.plus (wordRow m u h w i) (wordRow zeroSeq zeroSeq f v i)
def mixedRow (m u h w f v : ℕ→K) (i : ℕ) :=
  rowValue m u h w i+rowValue (fun _=>0) (fun _=>0) f v i

theorem mixed_read (g : K) (m u h w f v : Seq) (i : Fin 12) :
    Packing.read g (mixedExpr m u h w f v i)=
      mixedRow (values g m) (values g u) (values g h) (values g w) (values g f) (values g v) i := by
  fin_cases i <;> rfl

def rowTarget (t : ZP) (i : ℕ) := if i=0 then t else []

theorem original_sum (g y : K) (m u h w f v : Seq) (t : ZP)
    (checks : ∀i : Fin 12,Packing.read g (mixedExpr m u h w f v i)=IntegerPolyRootReplay.eval (rowTarget t i) g) :
    hor4 y (values g m)*hor9 y (values g u)+hor10 y (values g h)*hor3 y (values g w)+
      hor10 y (values g f)*hor3 y (values g v)=IntegerPolyRootReplay.eval t g := by
  let p:=mixedRow (values g m) (values g u) (values g h) (values g w) (values g f) (values g v)
  have q (i : ℕ) (hi : i<12) : p i=if i=0 then IntegerPolyRootReplay.eval t g else 0:=by
    have c:=(mixed_read g m u h w f v ⟨i,hi⟩).symm.trans (checks ⟨i,hi⟩)
    change p i=IntegerPolyRootReplay.eval (rowTarget t i) g at c
    by_cases k : i=0 <;> simpa only [rowTarget,k,↓reduceIte,IntegerPolyRootReplay.eval] using c
  have mix (a b : ℕ→K) : hor12 y a+hor12 y b=hor12 y (fun i=>a i+b i):=by
    unfold hor12
    ring
  have zero := row_expansion y (fun _=>0) (fun _=>0) (values g f) (values g v)
  rw [show hor4 y (fun _=>0)=0 by simp [hor4],zero_mul,zero_add] at zero
  rw [row_expansion,zero,mix]
  change hor12 y p=_
  simp only [hor12,q 0 (by decide),q 1 (by decide),q 2 (by decide),q 3 (by decide),q 4 (by decide),q 5 (by decide),q 6 (by decide),q 7 (by decide),q 8 (by decide),q 9 (by decide),q 10 (by decide),q 11 (by decide),↓reduceIte,(by decide : (1:ℕ)≠0),OfNat.ofNat_ne_zero,mul_zero,add_zero]

end RKResearch.Certified.Graded.DepthEight.ShortFace
