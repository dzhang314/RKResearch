module

public import RKCert.ReviewedNative.PolynomialBivariateProjection
public import RKCert.ReviewedNative.PolynomialFunctionGrid

@[expose] public section

/-! A certificate for a polynomial identity in two variables. At each of
finitely many integer second coordinates, one packed integer equality
proves the coefficient identity in the first variable. The degree bound
in the second variable is obtained from the expression, not supplied. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing.GridCircuit
open Bivariate PolynomialFunctionGrid

inductive Circuit
  | atom (p : Outer)
  | plus (a b : Circuit)
  | minus (a b : Circuit)
  | times (a b : Circuit)

def specialize (k : Nat) : Outer → Expr
  | [] => .atom []
  | c::p => .plus c (.coeff (k:ℤ) (specialize k p))

def atSecond (k : Nat) : Circuit → Expr
  | .atom p => specialize k p
  | .plus a b => .plus (atSecond k a) (atSecond k b)
  | .minus a b => .minus (atSecond k a) (atSecond k b)
  | .times a b => .times (atSecond k a) (atSecond k b)

def order : Circuit → Nat
  | .atom p => p.length
  | .plus a b | .minus a b => max (order a) (order b)
  | .times a b => order a + order b

def atPoint {R : Type*} [CommRing R] (x y : R) : Circuit → R
  | .atom p => Bivariate.value x y p
  | .plus a b => atPoint x y a + atPoint x y b
  | .minus a b => atPoint x y a - atPoint x y b
  | .times a b => atPoint x y a * atPoint x y b

def rowCheck (p : Circuit) (k : Nat) :=
  let a := atSecond k p
  equalCheck (bound a + 1) a (.atom [])

def check (p : Circuit) := (List.range (order p + 1)).all (rowCheck p)

theorem read_specialize {R : Type*} [CommRing R] (x : R) (k : Nat) (p : Outer) :
    Packing.read x (specialize k p) = value x (k:R) p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [specialize,Packing.read,Int.cast_natCast,ih,value]

theorem read_atSecond {R : Type*} [CommRing R] (x : R) (k : Nat) (p : Circuit) :
    Packing.read x (atSecond k p) = atPoint x (k:R) p := by
  induction p <;> simp_all only [atSecond,Packing.read,read_specialize,atPoint]

variable {K : Type*} [Field K]

theorem outer_fits (x : K) (p : Outer) : Fits p.length (fun t => value x t p) := by
  induction p with
  | nil => exact constant 0
  | cons a p ih =>
    simpa only [List.length_cons,Nat.zero_max,Nat.add_comm,value] using
      (constant (Packing.read x a)).add ((argument (K:=K)).mul ih)

theorem circuit_fits (x : K) (p : Circuit) :
    Fits (order p) (fun y => atPoint x y p) := by
  induction p with
  | atom a => exact outer_fits x a
  | plus a b ha hb => exact ha.add hb
  | minus a b ha hb => exact ha.sub hb
  | times a b ha hb => exact ha.mul hb

theorem vanishes [CharZero K] (x y : K) (p : Circuit) (ok : check p = true) :
    atPoint x y p = 0 := by
  apply grid (circuit_fits x p) ((constant (0:K)).raise (Nat.zero_le (order p))) _ y
  intro j
  have v := List.all_eq_true.mp ok j.val (List.mem_range.mpr j.isLt)
  have q := eq_of_packed x v
  exact (read_atSecond x j.val p).symm.trans q

end RKResearch.Certified.IntegerPolyRootReplay.Packing.GridCircuit
