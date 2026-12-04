module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningPolynomials
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open IntegerPolyRootReplay Polynomial

local instance : Fact (Nat.Prime 337) := ⟨by norm_num⟩
abbrev ResidueField := ZMod 337

/-- The small arithmetic is valid at a hypothetical root in the algebraic
closure; no attempt is made to enumerate roots of the opening polynomial
or to reduce a characteristic-zero point. -/
theorem coprime_of_root_nonzero (H : ZP) (z : ℤ)
    (nonzero : ∀ {K : Type} [Field K], (337:K)=0 → ∀u:K,
      IntegerPolyRootReplay.eval H u=0 → Legendre.FullFourth.norm (z:K) u u≠0) :
    IsCoprime (IntegerPolyRootReplay.eval H (X:ResidueField[X])) (normPoly (z:ResidueField)) := by
  let E := AlgebraicClosure ResidueField
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ResidueField) (K := E) _ _).mpr
  intro u
  by_cases h : aeval u (IntegerPolyRootReplay.eval H (X:ResidueField[X]))=0
  · right
    let e := Polynomial.eval₂RingHom (algebraMap ResidueField E) u
    have hx : e (IntegerPolyRootReplay.eval H (X:ResidueField[X]))=0 := h
    rw [IntegerPolyRootReplay.Kronecker.map_horner] at hx
    have x : e (X:ResidueField[X])=u := Polynomial.eval₂_X _ _
    rw [x] at hx
    have p : (337:ResidueField)=0 := by decide
    have c := congrArg (algebraMap ResidueField E) p
    rw [map_ofNat,map_zero] at c
    rw [Polynomial.aeval_def,←Polynomial.eval_map,normPoly_map,map_intCast,normPoly_eval]
    exact nonzero c u hx
  · exact Or.inl h

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
