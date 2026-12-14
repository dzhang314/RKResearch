module

public import RKCert.ReviewedNative.IntegerPolyPacking
public import Init.Data.Int.Bitwise.Lemmas

@[expose] public section

/-! Packed quotient candidates from one integer division. Soundness uses
only an exact integer equality and the checked coefficient-norm bound. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.PackedResidueProduct

def pack (w : Nat) : ZP → Int
  | [] => 0
  | a :: as => a + (pack w as <<< w)

theorem pack_eq_eval (w : Nat) (p : ZP) :
    pack w p = eval p ((2^w : Nat) : Int) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pack, eval, Int.shiftLeft_eq', ih, Int.cast_id]
    rw [Int.mul_comm (eval p ((2^w : Nat) : Int))]

/-- Candidate signed digits; every use of the candidate still pays both guards. -/
def unpack (w : Nat) : Nat → Int → ZP
  | 0, _ => []
  | n+1, v =>
    let carry := (v + ((1 : Int) <<< (w-1))) >>> w
    (v - (carry <<< w)) :: unpack w n carry

/-- Return a quotient candidate and then a remainder candidate. -/
def candidates (w degree : Nat) (P p q : ZP) : ZP × ZP :=
  let m := pack w P
  let n := pack w p * pack w q
  let v := (n+m/2)/m
  (unpack w (p.length+q.length-1-degree) v, unpack w degree (n-m*v))

def packedEq (w : Nat) (P p q quotient remainder : ZP) : Prop :=
  pack w p * pack w q - pack w remainder = pack w P * pack w quotient

def coefficientCost (P p q quotient remainder : ZP) : Nat :=
  Packing.norm p * Packing.norm q + Packing.norm remainder +
    Packing.norm P * Packing.norm quotient

/-- No assumption about the candidate generator is used in this theorem. -/
theorem remainder_sound {K : Type*} [CommRing K] {x : K}
    {w : Nat} {P p q quotient remainder : ZP} (root : eval P x = 0)
    (packed : packedEq w P p q quotient remainder)
    (small : coefficientCost P p q quotient remainder < 2^w) :
    eval remainder x = eval p x * eval q x := by
  let expr : Packing.Expr :=
    .minus (.times (.atom p) (.atom q)) (.atom remainder)
  have hh : Packing.read ((2^w : Nat) : Int) expr =
      eval P ((2^w : Nat) : Int) * eval quotient ((2^w : Nat) : Int) := by
    simpa only [packedEq, pack_eq_eval, expr, Packing.read] using packed
  have hb : Packing.bound expr + Packing.norm P * Packing.norm quotient < 2^w := small
  have h := Packing.quotient_from_packed x root hh hb
  exact (sub_eq_zero.mp (show eval p x * eval q x - eval remainder x = 0 from h)).symm

end RKResearch.Certified.IntegerPolyRootReplay.PackedResidueProduct
