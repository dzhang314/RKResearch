module

public import RKCert.ReviewedNative.SDIRK8NineMissingShortDiagonals
public import RKCert.ReviewedNative.QuadraticPackedRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Restrict two genuine cubics to a prescribed base root. The checked rows
are exact integer identities before evaluation; the only scalar cancellation
is a separately verified nonzero constant. -/
namespace RKResearch.Certified.Graded.DepthNine.ClosedFiber
open DepthEight.LostHead DepthEight.ShortFace OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def rowMod (f : ZP) (q h : Seq) (c : ℤ) (i : ℕ) : Expr :=
  .plus (.times (.atom f) (.atom (q i))) (.coeff c (.atom (h i)))

variable {K : Type*} [Field K]

theorem two_cubics_restrict (g y : K) (m u l v q h : Seq) (f : ZP) (c : ℤ)
    (cf : (c:K)≠0) (base : eval f g=0) (hm : hor4 y (values g m)=0)
    (hl : hor10 y (values g l)=0)
    (rows : ∀i : Fin 12,read g (wordRow m u l v i)=read g (rowMod f q h c i)) :
    hor12 y (values g h)=0 := by
  let r:=rowValue (values g m) (values g u) (values g l) (values g v)
  have rr (i : Fin 12) : read g (wordRow m u l v i)=r i:=by fin_cases i <;> rfl
  have each (i : ℕ) (hi : i<12) : r i=(c:K)*values g h i:=by
    have t:=(rr ⟨i,hi⟩).symm.trans (rows ⟨i,hi⟩)
    change r i=eval f g*eval (q i) g+(c:K)*values g h i at t
    simpa only [base,zero_mul,zero_add] using t
  have expansion:=row_expansion y (values g m) (values g u) (values g l) (values g v)
  rw [hm,hl,zero_mul,zero_mul,zero_add] at expansion
  have pull : hor12 y r=(c:K)*hor12 y (values g h):=by
    unfold hor12
    rw [each 0 (by decide),each 1 (by decide),each 2 (by decide),each 3 (by decide),each 4 (by decide),each 5 (by decide),each 6 (by decide),each 7 (by decide),each 8 (by decide),each 9 (by decide),each 10 (by decide),each 11 (by decide)]
    ring
  exact (mul_eq_zero.mp (pull.symm.trans expansion.symm)).resolve_left cf

structure Section (f : ZP) (law : QuadraticPackedRead.Law) (yr : QuadraticPackedRead.Form)
    (g y z : K) [CharZero K] : Prop where
  base : eval f g=0
  quadratic : QuadraticPackedRead.holds law g z
  opposite : QuadraticPackedRead.val yr g z=y

end RKResearch.Certified.Graded.DepthNine.ClosedFiber
