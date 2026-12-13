module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockPackedRowCertificate

@[expose] public section

/-! Change only the affine carry results of an already checked
row or chunk. No source atom is evaluated or checked again. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

def quadraticDoublePackedRowRetarget :
    List QuadraticDoublePackedRowCell → List ℤ → List QuadraticDoublePackedRowCell
  | c::cs,v::vs => ⟨c.atom,c.carry,v⟩::quadraticDoublePackedRowRetarget cs vs
  | _,_ => []

def QuadraticDoublePackedRowHopsFit (x h : ℤ) :
    ℕ → List QuadraticDoublePackedRowCell → List ℤ → Prop
  | _,[],[] => True
  | n,c::cs,v::vs =>
      ((2:ℤ)^n*c.atom+x*quadraticDoublePackedRowHead h (quadraticDoublePackedRowRetarget cs vs))%
        (quadraticDoublePackedModulus:ℤ)=v ∧
      QuadraticDoublePackedRowHopsFit x h (n-1) cs vs
  | _,_,_ => False

/-- Existing source carries are reused unchanged. Each new
sign needs only its own short affine transitions. -/
theorem quadratic_double_packed_row_retarget_fit (x h y k : ℤ) {n : ℕ} {p : List ZP}
    {cells : List QuadraticDoublePackedRowCell} {values : List ℤ}
    (f : QuadraticDoublePackedRowChunkFit x h n p cells)
    (g : QuadraticDoublePackedRowHopsFit y k n cells values) :
    QuadraticDoublePackedRowChunkFit y k n p (quadraticDoublePackedRowRetarget cells values) := by
  induction f generalizing values with
  | nil n =>
    cases values with
    | nil => exact .nil n
    | cons v vs => exact False.elim g
  | @cons n p ps c cs ha hh next ih =>
    cases values with
    | nil => exact False.elim g
    | cons v vs =>
      change ((2:ℤ)^n*c.atom+y*quadraticDoublePackedRowHead k (quadraticDoublePackedRowRetarget cs vs))%
        (quadraticDoublePackedModulus:ℤ)=v ∧ QuadraticDoublePackedRowHopsFit y k (n-1) cs vs at g
      exact .cons ha g.1 (ih g.2)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
