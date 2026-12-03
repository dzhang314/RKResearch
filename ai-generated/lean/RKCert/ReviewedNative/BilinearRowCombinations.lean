module

public import RKCert.ReviewedNative.GradedIntegralCutCoordinates
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.SmallProjectiveCubicCut.Combinations
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open Graded.IntegralWord

structure Witness where
  a : ZP
  b : ZP
  c : ZP
  n : ℤ

def diff (w : Witness) (a b c t : ZP) : Expr:=
  .minus (.plus (.plus (.times (.atom w.a) (.atom a)) (.times (.atom w.b) (.atom b)))
    (.times (.atom w.c) (.atom c))) (.coeff w.n (.atom t))

def checks (B slots : ℕ) (P : ZP) (w : Witness) (a b c t : Bi ZP) : Bool:=
  decodedCheck B slots (diff w a.zz b.zz c.zz t.zz) P &&
    (decodedCheck B slots (diff w a.xz b.xz c.xz t.xz) P &&
    (decodedCheck B slots (diff w a.zx b.zx c.zx t.zx) P &&
     decodedCheck B slots (diff w a.xx b.xx c.xx t.xx) P))

def obs {K : Type*} [CommRing K] (g : K) (q : Bi ZP) (x y : K) : K:=
  (onBi (fun p:ZP=>eval p g) q).eval ⟨x,1⟩ ⟨y,1⟩

/-- A coefficientwise integral row witness transfers a bilateral incidence
at any physical root. Only its literal scalar denominator need be nonzero. -/
theorem transferable {K : Type*} [Field K] [CharZero K] (g x y : K) {P : ZP}
    {B slots : ℕ} (w : Witness) (a b c t : Bi ZP) (root : eval P g=0) (nz : w.n≠0)
    (chk : checks B slots P w a b c t=true)
    (ea : obs g a x y=0) (eb : obs g b x y=0) (ec : obs g c x y=0) : obs g t x y=0 := by
  rw [checks,Bool.and_eq_true_iff,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at chk
  obtain ⟨e0,e1,e2,e3⟩:=chk
  have h0:=read_eq_zero_of_decoded g root e0
  have h1:=read_eq_zero_of_decoded g root e1
  have h2:=read_eq_zero_of_decoded g root e2
  have h3:=read_eq_zero_of_decoded g root e3
  simp only [diff,Packing.read] at h0 h1 h2 h3
  have v : (w.n:K)*obs g t x y=0:=by
    simp only [obs,onBi,Bi.eval,mul_one] at ea eb ec ⊢
    linear_combination (eval w.a g)*ea+(eval w.b g)*eb+(eval w.c g)*ec-h0-x*h1-y*h2-x*y*h3
  exact (mul_eq_zero.mp v).resolve_left (Int.cast_ne_zero.mpr nz)

end RKResearch.Certified.SmallProjectiveCubicCut.Combinations
