module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralInputs
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! A checked suffix can be plugged into the original tensor.
The first stage uses just the three original atoms in bands 17
and 18. The countdown remains the original total-degree scale. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open RegularClock
open IntegerPolyRootReplay (ZP)

def quadraticDoubleScaledContinue {R : Type*} [CommRing R] (g x y : R) :
    ℕ → List (List ZP) → R → R
  | _,[],h => h
  | n,p::ps,h => quadraticDoubleScaledRow g x n p+y*quadraticDoubleScaledContinue g x y (n-1) ps h

theorem quadratic_double_scaled_tensor_continue {R : Type*} [CommRing R] (g x y : R)
    (n : ℕ) (p q : List (List ZP)) :
    quadraticDoubleScaledTensor g x y n (p++q)=
      quadraticDoubleScaledContinue g x y n p (quadraticDoubleScaledTensor g x y (n-p.length) q) := by
  induction p generalizing n with
  | nil => simp only [List.nil_append,List.length_nil,Nat.sub_zero,quadraticDoubleScaledContinue]
  | cons a p ih =>
    have e : (n-1)-p.length=n-(a::p).length := by
      simp only [List.length_cons]
      omega
    simp only [List.cons_append,quadraticDoubleScaledTensor,quadraticDoubleScaledContinue,ih,e]

noncomputable def quadraticDoubleLiteralHighTwo (z : ℤ) : QuadraticDoubleTimeModel :=
  quadraticDoubleScaledTensor quadraticDoubleLiteralTime
    (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z) 1 [SymmetricSource.q17,SymmetricSource.q18]

def quadraticDoubleHigh17First : ZP := SymmetricSource.q17.getD 0 []
def quadraticDoubleHigh17Second : ZP := SymmetricSource.q17.getD 1 []
def quadraticDoubleHigh18 : ZP := SymmetricSource.q18.getD 0 []

theorem quadratic_double_literal_high_two_exact (z : ℤ) :
    quadraticDoubleLiteralHighTwo z=
      2*IntegerPolyRootReplay.eval (quadraticDoubleHigh17First.take 6) quadraticDoubleLiteralTime+
        quadraticDoubleLiteralX z*IntegerPolyRootReplay.eval (quadraticDoubleHigh17Second.take 6)
          quadraticDoubleLiteralTime+
        quadraticDoubleLiteralY z*IntegerPolyRootReplay.eval (quadraticDoubleHigh18.take 6)
          quadraticDoubleLiteralTime := by
  have h : SymmetricSource.q17=[quadraticDoubleHigh17First,quadraticDoubleHigh17Second] := rfl
  have k : SymmetricSource.q18=[quadraticDoubleHigh18] := rfl
  rw [quadraticDoubleLiteralHighTwo,h,k]
  simp only [quadraticDoubleScaledTensor,quadraticDoubleScaledRow,Nat.reduceSub,pow_zero,pow_one,one_mul,
    mul_zero,add_zero]

theorem quadratic_double_literal_tensor_high_two (z : ℤ) :
    quadraticDoubleLiteralTensor z=
      quadraticDoubleScaledContinue quadraticDoubleLiteralTime (quadraticDoubleLiteralX z)
        (quadraticDoubleLiteralY z) 18 (SymmetricSource.coefficients.take 17) (quadraticDoubleLiteralHighTwo z) := by
  let T := quadraticDoubleScaledTensor quadraticDoubleLiteralTime (quadraticDoubleLiteralX z)
    (quadraticDoubleLiteralY z)
  have h : T 18 SymmetricSource.coefficients=
      T 18 (SymmetricSource.coefficients.take 17++SymmetricSource.coefficients.drop 17) :=
    congrArg (T 18) (List.take_append_drop 17 SymmetricSource.coefficients).symm
  change T 18 SymmetricSource.coefficients=_
  rw [h]
  exact quadratic_double_scaled_tensor_continue quadraticDoubleLiteralTime (quadraticDoubleLiteralX z)
    (quadraticDoubleLiteralY z) 18 (SymmetricSource.coefficients.take 17) (SymmetricSource.coefficients.drop 17)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
