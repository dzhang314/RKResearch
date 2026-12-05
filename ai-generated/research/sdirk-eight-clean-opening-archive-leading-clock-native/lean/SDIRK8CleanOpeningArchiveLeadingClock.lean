module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import RKCert.ReviewedNative.PolynomialFixedCapRead
import Mathlib.Data.List.GetD

@[expose] public section

/-! Read only the prescribed triangle edge of the original
symmetric tensor. The linear Horner lemma and the tensor
recursion work over any commutative ring, including when
a prescribed top coefficient vanishes. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock
open Polynomial IntegerPolyRootReplay KroneckerSource
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

/-- A linear inner Horner argument with top coefficient one.
At any allowed cap d, the top coefficient is just the d-th input. -/
theorem nested_monic_linear_read (a : R[X]) (ha : AtCap a 1 (1:R))
    (t : List R) (d : ℕ) (ht : t.length-1≤d) :
    AtCap (horner a (t.map C)) d (t.getD d 0) := by
  induction t generalizing d with
  | nil =>
    simpa only [List.map_nil,horner,List.getD_nil] using (PolynomialCapRead.zero (R:=R) d)
  | cons x t ih =>
    cases d with
    | zero =>
      have hz : t.length=0 := by
        simp only [List.length_cons] at ht
        omega
      have he : t=[] := List.length_eq_zero_iff.mp hz
      subst t
      simpa only [List.map_cons,List.map_nil,horner,mul_zero,add_zero,List.getD_cons_zero]
        using PolynomialCapRead.constant x
    | succ d =>
      have htail : t.length-1≤d := by
        simp only [List.length_cons] at ht
        omega
      have hp : AtCap (a*horner a (t.map C)) (d+1) (t.getD d 0) := by
        simpa only [Nat.add_comm 1 d,one_mul] using PolynomialCapRead.mul ha (ih d htail)
      have hx : AtCap (C x) (d+1) (0:R) := PolynomialCapRead.widen (PolynomialCapRead.constant x) (Nat.zero_lt_succ d)
      simpa only [List.map_cons,horner,List.getD_cons_succ,zero_add] using PolynomialCapRead.add hx hp

/-- Only the antidiagonal i+j=d of the tensor matters when
the sum is C u+X and the product is C u*X. -/
def tensorOppositeTop (g u : R) : ℕ→List (List ZP)→R
  | _, []=>0
  | 0, p::_=>IntegerPolyRootReplay.eval (p.getD 0 []) g
  | d+1, p::t=>IntegerPolyRootReplay.eval (p.getD (d+1) []) g+
      u*tensorOppositeTop g u d t

theorem tensor_opposite_top (g u : R) (t : List (List ZP)) (d : ℕ)
    (h : triangleDegree t≤d) :
    AtCap (tensorValue (C g) (C u+X) (C u*X) t) d (tensorOppositeTop g u d t) := by
  have ha : AtCap (C u+X) 1 (1:R) := by
    simpa only [zero_add] using PolynomialCapRead.add (PolynomialCapRead.widen (PolynomialCapRead.constant u) (by decide : 0<1)) PolynomialCapRead.X_read
  have hb : AtCap (C u*X) 1 u := by
    simpa only [mul_one] using PolynomialCapRead.const_mul u PolynomialCapRead.X_read
  have col (p : List ZP) (n : ℕ) (hl : p.length-1≤n) :
      AtCap (horner (C u+X) (p.map (fun f=>IntegerPolyRootReplay.eval f (C g))))
        n (IntegerPolyRootReplay.eval (p.getD n []) g) := by
    let vals:=p.map (fun f=>IntegerPolyRootReplay.eval f g)
    have hh:=nested_monic_linear_read (C u+X) ha vals n
      (by simpa only [vals,List.length_map] using hl)
    have eq : vals.getD n (0:R)=IntegerPolyRootReplay.eval (p.getD n []) g := by
      change (p.map (fun f=>IntegerPolyRootReplay.eval f g)).getD n
        (IntegerPolyRootReplay.eval ([]:ZP) g)=_
      exact List.getD_map p ([]:ZP) (n:=n) (fun f=>IntegerPolyRootReplay.eval f g)
    rw [eq] at hh
    simpa only [vals,List.map_map,Function.comp_def,Kronecker.map_horner] using hh
  induction t generalizing d with
  | nil =>
    cases d <;> simpa only [tensorValue,List.map_nil,horner,tensorOppositeTop]
      using (PolynomialCapRead.zero (R:=R) _)
  | cons p t ih =>
    cases t with
    | nil =>
      have hp : p.length-1≤d := by simpa only [triangleDegree] using h
      cases d with
      | zero =>
        simpa only [tensorValue,List.map_cons,List.map_nil,horner,mul_zero,add_zero,tensorOppositeTop]
          using col p 0 hp
      | succ d =>
        simpa only [tensorValue,List.map_cons,List.map_nil,horner,tensorOppositeTop,mul_zero,add_zero]
          using col p (d+1) hp
    | cons q r =>
      have hp : p.length-1≤d := (le_max_left _ _).trans h
      have ht : 1+triangleDegree (q::r)≤d := (le_max_right _ _).trans h
      cases d with
      | zero=>omega
      | succ d =>
        have tail:=ih d (by omega)
        have hm : AtCap ((C u*X)*tensorValue (C g) (C u+X) (C u*X) (q::r))
            (d+1) (u*tensorOppositeTop g u d (q::r)) := by
          simpa only [Nat.add_comm 1 d] using PolynomialCapRead.mul hb tail
        change AtCap (horner (C u+X) (p.map (fun f=>IntegerPolyRootReplay.eval f (C g)))+
          (C u*X)*tensorValue (C g) (C u+X) (C u*X) (q::r))
          (d+1) (IntegerPolyRootReplay.eval (p.getD (d+1) []) g+
            u*tensorOppositeTop g u d (q::r))
        exact PolynomialCapRead.add (col p (d+1) hp) hm

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open Polynomial RegularClock RegularClock.KroneckerSource
open RKResearch.Certified.PolynomialCapRead

variable {R : Type*} [CommRing R]

def leadingArchiveClock (g u : R) : R :=
  FrontClock.tensorOppositeTop g u 18 SymmetricSource.coefficients

/-- The actual coefficient at opposite cap 18, with no
division or nonvanishing premise on g,u or the leading read. -/
theorem archive_opposite_S_top (g u : R) :
    AtCap (archiveOppositeS g u) 18 (leadingArchiveClock g u) :=
  FrontClock.tensor_opposite_top g u SymmetricSource.coefficients 18
    coefficients_triangle.le

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
