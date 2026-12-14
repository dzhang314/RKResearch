module

public import AuditSDIRK8ForkGate
public import AuditCubicReadouts
public import RKCert.ReviewedNative.SDIRK8PrimitiveMArmData
public import RKCert.ReviewedNative.SDIRK8Q4CenteredMomentData
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.ForkGate

open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (read data Expr)
open IntegerPolyRootReplay.ScaledResidueChain (Value)
open CubicCoeffGate (d v)

def fixed (j : Int) : Expr := .coeff (d^2) (.times (.atom [j,-1]) (.atom [j,-1]))

def actualS (i : Fin 5) : Expr :=
  ![fixed 26, fixed 104, fixed 182, CubicCoeffGate.sq, v PrimitiveMArm.squareOut] i

def actualQ (i : Fin 5) : Value :=
  let q4 : Value := ⟨CenteredF.Q4Data.localScale, CenteredF.Q4Data.residue⟩
  ![CubicCoeffGate.q0, CubicCoeffGate.q1, CubicCoeffGate.q2, CubicCoeffGate.q3, q4] i

def actualC (i : Fin 3) : Value :=
  ![CubicCoeffGate.c1, CubicCoeffGate.c2, CubicCoeffGate.c3] i

def numerator : Expr :=
  cofNum actualS (v ∘ actualQ) CubicCoeffGate.z (v (actualC 0)) (v (actualC 1)) (v (actualC 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem checkS (i : Fin 5) : SmallResidue.reduceCoeffs 19 (data (actualS i)) = smallS i := by
  fin_cases i <;> decide +kernel

theorem checkQ (i : Fin 5) : SmallResidue.reduceCoeffs 19 (data (v (actualQ i))) = smallQ i := by
  fin_cases i <;> decide +kernel

theorem checkC (i : Fin 3) : SmallResidue.reduceCoeffs 19 (data (v (actualC i))) = smallC i := by
  fin_cases i <;> decide +kernel

theorem checkZ : SmallResidue.reduceCoeffs 19 (data CubicCoeffGate.z) = smallZ := by
  decide +kernel

section
variable {R : Type*} [CommRing R] {y : R}

theorem read_product (ps : List Expr) :
    read y (product ps) = (ps.map (read y)).prod := by
  induction ps with
  | nil => simp [product, Packing.read, eval]
  | cons a ps ih =>
    change read y a * read y (product ps) = (read y a) * (ps.map (read y)).prod
    rw [ih]

theorem read_total (ps : List Expr) : read y (total ps) = (ps.map (read y)).sum := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    change read y a + read y (total ps) = read y a + (ps.map (read y)).sum
    rw [ih]

def scalar (S Q : Fin 5 → R) (z c1 c2 c3 : R) : R :=
  let t := 4*c1+z*(4*c2+3*(z*c3))
  ((List.finRange 5).map fun i =>
    let J := headExcept i
    let u := t+c3*S i
    let q := (J.map Q).prod
    let v := ((pairs J).map fun jk => S jk.1 - S jk.2).prod
    ((if i.val % 2 = 0 then 1 else -1 : Int) : R) * (u*u*q*v)).sum

theorem read_cofNum (S Q : Fin 5 → Expr) (z c1 c2 c3 : Expr) :
    read y (cofNum S Q z c1 c2 c3) =
      scalar (read y ∘ S) (read y ∘ Q) (read y z) (read y c1) (read y c2) (read y c3) := by
  simp only [cofNum, scalar, read_total, List.map_map, Function.comp_def,
    read_product, Packing.read, Int.cast_ofNat]

private theorem restore (hp : (19 : R) = 0) {p : Expr} {a : ZP}
    (checked : SmallResidue.reduceCoeffs 19 (data p) = a) :
    eval a y = read y p := by
  rw [← checked, SmallResidue.eval_coefficients 19 (by simpa only [Int.cast_ofNat] using hp)]
  exact Packing.data_eval y p

theorem eval_mod19 (root : eval P y = 0) (hp : (19 : R) = 0) :
    read y numerator * eval inv y = 1 := by
  have hk : eval h y = 0 :=
    (SmallResidue.eval_coefficients 19 (by simpa only [Int.cast_ofNat] using hp) P y).trans root
  have eS : (fun i => eval (smallS i) y) = read y ∘ actualS :=
    funext (fun i => restore hp (checkS i))
  have eQ : (fun i => eval (smallQ i) y) = read y ∘ v ∘ actualQ :=
    funext (fun i => restore hp (checkQ i))
  have hs : read y smallNumerator = read y numerator := by
    rw [smallNumerator, numerator, read_cofNum, read_cofNum]
    change scalar (fun i => eval (smallS i) y) (fun i => eval (smallQ i) y)
      (eval smallZ y) (eval (smallC 0) y) (eval (smallC 1) y) (eval (smallC 2) y) = _
    rw [eS, eQ, restore hp checkZ, restore hp (checkC 0),
      restore hp (checkC 1), restore hp (checkC 2)]
  rw [← hs]
  exact eval_small hk hp

end
#print axioms eval_mod19
end RKResearch.Certified.SDIRK8ACWordWitness.ForkGate
