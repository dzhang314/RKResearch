module

public import RKCert.ReviewedNative.ThreeBilinearSegre
public import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two powers of the polynomial variable follow from proportional
constant columns. No scalar or coordinate needs to be invertible. -/
namespace RKResearch.Certified.PolynomialRankOneConstantColumns
open RKResearch.Certified.SmallProjectiveCubicCut
open Polynomial

variable {R : Type*} [CommRing R]

def add (a b : Segre.Col R) : Segre.Col R := ⟨a.a+b.a,a.b+b.b,a.c+b.c⟩
def scale (x : R) (a : Segre.Col R) : Segre.Col R := ⟨x*a.a,x*a.b,x*a.c⟩

theorem det_rank_one_split (x s t u : R) (line a b c : Segre.Col R) :
    Segre.det (add (scale s line) (scale x a))
      (add (scale t line) (scale x b)) (add (scale u line) (scale x c))=
    x^2*(s*Segre.det line b c+t*Segre.det a line c+u*Segre.det a b line+x*Segre.det a b c) := by
  simp only [Segre.det,add,scale]
  ring

def constant (a : Segre.Col R[X]) : Segre.Col R :=
  ⟨a.a.coeff 0,a.b.coeff 0,a.c.coeff 0⟩
noncomputable def liftConstant (a : Segre.Col R) : Segre.Col R[X] := ⟨C a.a,C a.b,C a.c⟩
noncomputable def tail (a : Segre.Col R[X]) : Segre.Col R[X] :=
  ⟨a.a.divX,a.b.divX,a.c.divX⟩

private theorem split_entry (p : R[X]) : C (p.coeff 0)+X*p.divX=p :=
  (add_comm _ _).trans (X_mul_divX_add p)

private theorem split (a : Segre.Col R[X]) : add (liftConstant (constant a)) (scale X (tail a))=a := by
  cases a
  simp only [add,liftConstant,constant,scale,tail,split_entry]

private theorem lift_scale (s : R) (a : Segre.Col R) :
    liftConstant (scale s a)=scale (C s) (liftConstant a) := by
  simp only [liftConstant,scale,map_mul]

/-- A witness for divisibility by X² is exhibited by the rank-one
constant expansion, even over coefficient rings with zero divisors. -/
theorem det_X_sq_of_common_constant (a b c : Segre.Col R[X]) (w : Segre.Col R)
    (s t u : R) (ha : constant a=scale s w) (hb : constant b=scale t w)
    (hc : constant c=scale u w) : (X:R[X])^2∣Segre.det a b c := by
  rw [←split a,←split b,←split c,ha,hb,hc]
  simp only [lift_scale,det_rank_one_split]
  exact dvd_mul_right _ _

end RKResearch.Certified.PolynomialRankOneConstantColumns
