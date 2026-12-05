module

public import RKCert.ReviewedNative.IntegralWordLeadingCoeff
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHead
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only the double-hop part of the literal signed tail
contributes at the prescribed opposite-leading degree. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial SmallProjectiveCubicCut IntegralWord
open IntegralWord.CapLead

variable {R : Type*} [CommRing R]

private theorem plus_cap {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p+q).natDegree≤d :=
  natDegree_add_le_of_degree_le hp hq

private theorem minus_cap {p q : R[X]} {d : ℕ}
    (hp : p.natDegree≤d) (hq : q.natDegree≤d) : (p-q).natDegree≤d := by
  simpa only [max_self] using natDegree_sub_le_of_le hp hq

private theorem tail_coefficients :
    ((-2*(3*X-2):R[X])).natDegree≤1 ∧
      ((2*(4*X-(1+2*X-X^2)*(2-X))):R[X]).natDegree≤3 ∧
      ((2*(4*X-(1+2*X-X^2)*(2-X))):R[X]).coeff 3=(-2:R) := by
  have a : (-2*(3*X-2):R[X])=C (4:R)-C (6:R)*X := by
    simp only [map_ofNat]
    ring
  have b : (2*(4*X-(1+2*X-X^2)*(2-X)):R[X])=
      -C (4:R)+C (2:R)*X+C (8:R)*X^2-C (2:R)*X^3 := by
    simp only [map_ofNat]
    ring
  have c0 (t : R) : (C t).natDegree≤0 := (natDegree_C t).le
  have cx (t : R) : (C t*X).natDegree≤1 := by
    simpa only [zero_add] using natDegree_mul_le_of_le (c0 t) natDegree_X_le
  have cp (t : R) (k : ℕ) : (C t*X^k).natDegree≤k := by
    have h : (X^k:R[X]).natDegree≤k := by
      simpa only [Nat.mul_one] using natDegree_pow_le_of_le k (natDegree_X_le (R:=R))
    simpa only [zero_add] using natDegree_mul_le_of_le (c0 t) h
  refine ⟨?_,?_,?_⟩
  · rw [a]
    exact minus_cap ((c0 4).trans (by decide)) (cx 6)
  · rw [b]
    exact minus_cap (plus_cap (plus_cap
      ((natDegree_neg_le_of_le (c0 4)).trans (by decide)) ((cx 2).trans (by decide)))
      ((cp 8 2).trans (by decide))) (cp 2 3)
  · rw [b]
    simp

/-- Same literal divided-monomial evaluator, with the
top signed tail's two compulsory strict hops. -/
def leadingSignedFlow (g : R) (w : List (Option (Pair R))) (j : ℕ) : R :=
  2*flow g (w++[none,none]) j

theorem signed_archive_flow_top (g : R) (w : Word R) (j : ℕ) (h : Paid w) :
    let p:=signedArchiveFlow (C g) X (w.map sourceLetter) j
    p.natDegree≤capSum w+3 ∧
      p.coeff (capSum w+3)=leadingSignedFlow g (w.map topLetter) j := by
  let m : Pair R[X] := ⟨1-C g-C g*X,1⟩
  have dmark : markDegree m≤1 := by
    change max (1-C g-C g*X).natDegree (1:R[X]).natDegree≤1
    have g0 : (C g).natDegree≤0 := (natDegree_C g).le
    have o0 : (1:R[X]).natDegree≤0 := natDegree_one.le
    have gx : (C g*X).natDegree≤1 := by
      simpa only [zero_add] using natDegree_mul_le_of_le g0 natDegree_X_le
    exact max_le (minus_cap ((minus_cap o0 g0).trans (by decide)) gx)
      (o0.trans (by decide))
  let w1 : Word R := w++[some (1,m),none]
  let w0 : Word R := w++[none,none]
  have h1 : Paid w1 := (paid_append _ _).2 ⟨h,⟨dmark,trivial⟩⟩
  have h0 : Paid w0 := (paid_append _ _).2 ⟨h,trivial⟩
  have s1 : capSum w1=capSum w+1 := by
    simp only [w1,capSum_append,capSum,Nat.add_zero]
  have s0 : capSum w0=capSum w := by
    simp only [w0,capSum_append,capSum,Nat.add_zero]
  have words1 : w1.map sourceLetter=w.map sourceLetter++[some m,none] := by
    simp only [w1,List.map_append,List.map_cons,List.map_nil,sourceLetter]
  have words0 : w0.map sourceLetter=w.map sourceLetter++[none,none] := by
    simp only [w0,List.map_append,List.map_cons,List.map_nil,sourceLetter]
  let p1:=flow (C g) (w1.map sourceLetter) j
  let p0:=flow (C g) (w0.map sourceLetter) j
  have p1cap : p1.natDegree≤capSum w+1 := by
    simpa only [p1,s1] using (flow_top g w1 j h1).1
  have p0cap : p0.natDegree≤capSum w := by
    simpa only [p0,s0] using (flow_top g w0 j h0).1
  have p0read : p0.coeff (capSum w)=flow g ((w.map topLetter)++[none,none]) j := by
    simpa only [p0,s0,w0,List.map_append,List.map_cons,List.map_nil,topLetter] using
      (flow_top g w0 j h0).2
  let a : R[X] := -2*(3*X-2)
  let b : R[X] := 2*(4*X-(1+2*X-X^2)*(2-X))
  obtain ⟨adeg,bdeg,btop⟩: a.natDegree≤1 ∧ b.natDegree≤3 ∧ b.coeff 3=(-2:R) :=
    tail_coefficients
  have left : (a*p1).natDegree≤capSum w+2 :=
    (natDegree_mul_le_of_le adeg p1cap).trans (by omega)
  have right : (b*p0).natDegree≤capSum w+3 :=
    (natDegree_mul_le_of_le bdeg p0cap).trans (by omega)
  change (a*flow (C g) (w.map sourceLetter++[some m,none]) j-
    b*flow (C g) (w.map sourceLetter++[none,none]) j).natDegree≤capSum w+3 ∧
    (a*flow (C g) (w.map sourceLetter++[some m,none]) j-
    b*flow (C g) (w.map sourceLetter++[none,none]) j).coeff (capSum w+3)=_
  rw [←words1,←words0]
  change (a*p1-b*p0).natDegree≤capSum w+3 ∧
    (a*p1-b*p0).coeff (capSum w+3)=2*flow g ((w.map topLetter)++[none,none]) j
  refine ⟨minus_cap (left.trans (by omega)) right,?_⟩
  rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (left.trans_lt (by omega)),
    show capSum w+3=3+capSum w from Nat.add_comm _ _,
    coeff_mul_add_eq_of_natDegree_le bdeg p0cap,btop,p0read]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
