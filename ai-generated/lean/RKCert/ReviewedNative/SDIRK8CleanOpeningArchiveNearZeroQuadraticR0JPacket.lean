module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The only right-hand inputs for the signed W=0 column 1
are the affine J numerator D and P₁. The six weights already
contain the minus sign, so the shifted outer sum is positive. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.ExteriorPencil.NormalizedColumns (scaleKernel)
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr read equalCheck eq_of_packed)

/-- Coefficients of D and P₁, including the factor 4 of stock J.
The monomial shifts remain outside these two-atom expressions. -/
def quadraticC1AffineCoeffs : Fin 6→ℤ×ℤ :=
  ![(0,-4),(-4,8),(4,-4),(12,-12),(-12,8),(8,-4)]

def quadraticC1JExpr (d : ℤ) (p : QuadraticTimeTapes) (i : Fin 6) (j : Fin 4) : Expr :=
  let c:=quadraticC1AffineCoeffs i
  .plus (.coeff c.1 (.atom (if j=0 then [d] else []))) (.coeff c.2 (.atom (p j)))

def quadraticC1FullExpr (d : ℤ) (p : QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP)
    (j : Fin 4) : Expr :=
  quadraticC2ExprSum (fun i=>
    let J:=quadraticC1JExpr d p i
    .times (.atom (shift [1] (quadraticC2Shift i)))
      (.plus (.times (.coeff 2 (.atom (w i 0))) (J j))
        (.times (.atom (w i 1)) (quadraticC2OmegaExpr J j))))

/-- Check exact integer tapes, with no time carry or truncation. -/
def quadraticC1ExactCheck (base : ℕ) (d : ℤ) (p : QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (r : QuadraticTimeTapes) (j : Fin 4) : Bool :=
  equalCheck base (quadraticC1FullExpr d p w j) (.atom (r j))

variable {R : Type*} [CommRing R]

private theorem quadratic_c1_affine_z_read (t z : R) (d : ℤ) (p : QuadraticTimeTapes) (i : Fin 6) :
    quadraticC2ZRead z (fun j=>read t (quadraticC1JExpr d p i j))=
      ((quadraticC1AffineCoeffs i).1:R)*(d:R)+
        ((quadraticC1AffineCoeffs i).2:R)*quadraticTapeRead t z p := by
  simp [quadraticC1JExpr,quadraticC2ZRead,quadraticTapeRead,IntegerPolyRootReplay.Packing.read,eval]
  ring

theorem quadratic_c1_j_actual_read (t z : R) (d : ℤ) (p : QuadraticTimeTapes) (i : Fin 6) :
    quadraticScaledJ t (d:R) (quadraticTapeRead t z p) (quadraticC2Pair i).1 (quadraticC2Pair i).2=
      t^(quadraticC2Shift i)*quadraticC2ZRead z (fun j=>read t (quadraticC1JExpr d p i j)) := by
  rw [quadratic_c1_affine_z_read]
  fin_cases i <;>
    simp [quadraticScaledJ,scaleKernel,quadraticSkew,quadraticC2Pair,quadraticC2Shift,
      quadraticC1AffineCoeffs] <;> ring

private theorem quadratic_c1_full_limb_read (t : R) (d : ℤ) (p : QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (j : Fin 4) :
    read t (quadraticC1FullExpr d p w j)=
      quadraticC2Sum (fun i=>t^(quadraticC2Shift i)*
        ((2*eval (w i 0) t)*read t (quadraticC1JExpr d p i j)+
          eval (w i 1) t*read t (quadraticC2OmegaExpr (quadraticC1JExpr d p i) j))) := by
  simp [quadraticC1FullExpr,quadraticC2ExprSum,quadraticC2Sum,IntegerPolyRootReplay.Packing.read,
    eval_shift,eval]

private theorem quadratic_c1_full_z_read (t z : R) (d : ℤ) (p : QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) :
    quadraticC2ZRead z (fun j=>read t (quadraticC1FullExpr d p w j))=
      quadraticC2Sum (fun i=>t^(quadraticC2Shift i)*
        ((2*eval (w i 0) t)*quadraticC2ZRead z (fun j=>read t (quadraticC1JExpr d p i j))+
          eval (w i 1) t*quadraticC2ZRead z
            (fun j=>read t (quadraticC2OmegaExpr (quadraticC1JExpr d p i) j)))) := by
  simp only [quadraticC2ZRead,quadratic_c1_full_limb_read,quadraticC2Sum]
  ring

theorem quadratic_r0_j_packet_read (t a z : R) (d : ℤ) (p : QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (hz : z^4=10*z^2-1) (ho : z^3-9*z=2*a) :
    quadraticC2ZRead z (fun j=>read t (quadraticC1FullExpr d p w j))=
      quadraticC2Sum (fun i=>
        (2*(eval (w i 0) t+a*eval (w i 1) t))*
          quadraticScaledJ t (d:R) (quadraticTapeRead t z p)
            (quadraticC2Pair i).1 (quadraticC2Pair i).2) := by
  have same (i : Fin 6) :
      t^(quadraticC2Shift i)*
        ((2*eval (w i 0) t)*quadraticC2ZRead z (fun j=>read t (quadraticC1JExpr d p i j))+
          eval (w i 1) t*quadraticC2ZRead z
            (fun j=>read t (quadraticC2OmegaExpr (quadraticC1JExpr d p i) j)))=
      (2*(eval (w i 0) t+a*eval (w i 1) t))*
        quadraticScaledJ t (d:R) (quadraticTapeRead t z p)
          (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
    rw [quadratic_c2_omega_z_read t z (quadraticC1JExpr d p i) hz,ho,
      quadratic_c1_j_actual_read t z d p i]
    ring
  rw [quadratic_c1_full_z_read]
  exact congrArg quadraticC2Sum (funext same)

theorem quadratic_r0_j_packed_exact (t z : R) (base : ℕ) (d : ℤ) (p : QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (r : QuadraticTimeTapes)
    (fit : ∀ j : Fin 4,quadraticC1ExactCheck base d p w r j=true) :
    quadraticC2ZRead z (fun j=>read t (quadraticC1FullExpr d p w j))=quadraticTapeRead t z r := by
  have a (j : Fin 4) : read t (quadraticC1FullExpr d p w j)=eval (r j) t := by
    have check : equalCheck base (quadraticC1FullExpr d p w j) (.atom (r j))=true := fit j
    exact eq_of_packed t check
  simp only [quadraticC2ZRead,quadraticTapeRead,a]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
