module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictWeightsRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact signed packed circuit for doubled W=0 c2.a.
Only the six paid powers and the previously fitted short strict
weights enter the read. Carry acceptance remains explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr read equalCheck eq_of_packed)

def quadraticC2ZRead {R : Type*} [CommRing R] (z : R) (p : Fin 4→R) : R :=
  p 0+p 1*z+p 2*z^2+p 3*z^3

def quadraticC2WCode : Fin 6→List (ℤ×Fin 7) :=
  ![[(-4,6),(8,5),(-4,4)],
    [(8,6),(-28,5),(28,4),(-8,3)],
    [(-4,6),(20,5),(-36,4),(28,3),(-8,2)],
    [(-12,6),(60,5),(-96,4),(52,3),(-8,2)],
    [(8,6),(-52,5),(128,4),(-148,3),(80,2),(-16,1)],
    [(-4,6),(32,5),(-104,4),(176,3),(-164,2),(80,1),(-16,0)]]

def quadraticC2Linear {R : Type*} [CommRing R] (w : List (ℤ×Fin 7)) (p : Fin 7→R) : R :=
  w.foldr (fun a s=>(a.1:R)*p a.2+s) 0

def quadraticC2TExpr (d : ℤ) (p : Fin 6→QuadraticTimeTapes) (k : Fin 7) (j : Fin 4) : Expr :=
  (![.atom (if j=0 then [d^6] else []),.coeff (d^5) (.atom (p 0 j)),
    .coeff (d^4) (.atom (p 1 j)),.coeff (d^3) (.atom (p 2 j)),
    .coeff (d^2) (.atom (p 3 j)),.coeff d (.atom (p 4 j)),.atom (p 5 j)] : Fin 7→Expr) k

def quadraticC2LinearExpr (w : List (ℤ×Fin 7)) (T : Fin 7→Fin 4→Expr) (j : Fin 4) : Expr :=
  w.foldr (fun a s=>.plus (.coeff a.1 (T a.2 j)) s) (.atom [])

def quadraticC2WExpr (T : Fin 7→Fin 4→Expr) (i : Fin 6) : Fin 4→Expr :=
  quadraticC2LinearExpr (quadraticC2WCode i) T

def quadraticC2OmegaExpr (p : Fin 4→Expr) : Fin 4→Expr :=
  ![.minus (.coeff (-1) (p 1)) (p 3),.minus (.coeff (-9) (p 0)) (p 2),
    .plus (p 1) (.coeff 9 (p 3)),.plus (p 0) (p 2)]

def quadraticC2ExprSum (f : Fin 6→Expr) : Expr :=
  .plus (.plus (.plus (.plus (.plus (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)

def quadraticC2FullExpr (T : Fin 7→Fin 4→Expr) (w : Fin 6→Fin 2→ZP) (j : Fin 4) : Expr :=
  .coeff (-1) (quadraticC2ExprSum (fun i=>
    let W:=quadraticC2WExpr T i
    .times (.atom (shift [1] (quadraticC2Shift i)))
      (.plus (.times (.coeff 2 (.atom (w i 0))) (W j))
        (.times (.atom (w i 1)) (quadraticC2OmegaExpr W j)))))

def quadraticC2TargetExpr (r c : QuadraticTimeTapes) (j : Fin 4) : Expr :=
  .plus (.atom (r j)) (.times (.atom (shift [1] 33)) (.atom (c j)))

def quadraticW0C2StrictCheck (j : Fin 4) : Bool :=
  equalCheck quadraticW0C2StrictBase
    (quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders)
      quadraticW0C2StrictWeights j)
    (quadraticC2TargetExpr quadraticW0C2StrictRemainder quadraticW0C2StrictCarry j)

variable {R : Type*} [CommRing R]

private theorem quadratic_c2_linear_expr_read (t : R) (w : List (ℤ×Fin 7))
    (T : Fin 7→Fin 4→Expr) (j : Fin 4) :
    read t (quadraticC2LinearExpr w T j)=
      quadraticC2Linear w (fun k=>read t (T k j)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change read t (.plus (.coeff a.1 (T a.2 j)) (quadraticC2LinearExpr w T j))=
      (a.1:R)*read t (T a.2 j)+quadraticC2Linear w (fun k=>read t (T k j))
    simp only [IntegerPolyRootReplay.Packing.read,ih]

private theorem quadratic_c2_linear_z_read (z : R) (w : List (ℤ×Fin 7)) (p : Fin 7→Fin 4→R) :
    quadraticC2ZRead z (fun j=>quadraticC2Linear w (fun k=>p k j))=
      quadraticC2Linear w (fun k=>quadraticC2ZRead z (p k)) := by
  induction w with
  | nil => simp [quadraticC2ZRead,quadraticC2Linear]
  | cons e w ih =>
    change quadraticC2ZRead z (fun j=>(e.1:R)*p e.2 j+quadraticC2Linear w (fun k=>p k j))=
      (e.1:R)*quadraticC2ZRead z (p e.2)+quadraticC2Linear w (fun k=>quadraticC2ZRead z (p k))
    rw [←ih]
    simp only [quadraticC2ZRead]
    ring

private theorem quadratic_c2_w_z_read (t z : R) (T : Fin 7→Fin 4→Expr) (i : Fin 6) :
    quadraticC2ZRead z (fun j=>read t (quadraticC2WExpr T i j))=
      quadraticC2Linear (quadraticC2WCode i) (fun k=>quadraticC2ZRead z (fun j=>read t (T k j))) := by
  simp only [quadraticC2WExpr,quadratic_c2_linear_expr_read]
  exact quadratic_c2_linear_z_read z (quadraticC2WCode i) (fun k j=>read t (T k j))

private theorem quadratic_c2_t_z_read (t z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes) (k : Fin 7) :
    quadraticC2ZRead z (fun j=>read t (quadraticC2TExpr d p k j))=
      quadraticHomogeneousPowerTerms (d:R) (fun i=>quadraticTapeRead t z (p i)) k := by
  fin_cases k <;>
    simp [quadraticC2ZRead,quadraticC2TExpr,quadraticHomogeneousPowerTerms,IntegerPolyRootReplay.Packing.read,eval,
      quadraticTapeRead,Int.cast_pow] <;> ring

private theorem quadratic_c2_w_code_actual (g d : R) (p : Fin 6→R) (i : Fin 6) :
    quadraticScaledW g (quadraticSharedPairs d p) (quadraticC2Pair i).1 (quadraticC2Pair i).2=
      g^(quadraticC2Shift i)*quadraticC2Linear (quadraticC2WCode i) (quadraticHomogeneousPowerTerms d p) := by
  fin_cases i <;>
    simp [quadraticScaledW,quadraticSkew,quadraticSharedPairs,quadraticC2Pair,quadraticC2Shift,
      quadraticC2WCode,quadraticC2Linear] <;> ring

private theorem quadratic_c2_w_actual (t z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes) (i : Fin 6) :
    quadraticScaledW t (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k)))
      (quadraticC2Pair i).1 (quadraticC2Pair i).2=
      t^(quadraticC2Shift i)*quadraticC2ZRead z
        (fun j=>read t (quadraticC2WExpr (quadraticC2TExpr d p) i j)) := by
  have tr := funext (quadratic_c2_t_z_read t z d p)
  rw [quadratic_c2_w_code_actual,quadratic_c2_w_z_read,tr]

private theorem quadratic_c2_omega_z_read (t z : R) (p : Fin 4→Expr) (hz : z^4=10*z^2-1) :
    quadraticC2ZRead z (fun j=>read t (quadraticC2OmegaExpr p j))=
      (z^3-9*z)*quadraticC2ZRead z (fun j=>read t (p j)) := by
  unfold quadraticC2ZRead
  rw [quadratic_r0_omega_stencil z (read t (p 0)) (read t (p 1)) (read t (p 2)) (read t (p 3)) hz]
  simp [quadraticC2OmegaExpr,IntegerPolyRootReplay.Packing.read]

private theorem quadratic_c2_full_limb_read (t : R) (T : Fin 7→Fin 4→Expr)
    (w : Fin 6→Fin 2→ZP) (j : Fin 4) :
    read t (quadraticC2FullExpr T w j)=
      -quadraticC2Sum (fun i=>t^(quadraticC2Shift i)*
        ((2*eval (w i 0) t)*read t (quadraticC2WExpr T i j)+
          eval (w i 1) t*read t (quadraticC2OmegaExpr (quadraticC2WExpr T i) j))) := by
  simp [quadraticC2FullExpr,quadraticC2ExprSum,quadraticC2Sum,IntegerPolyRootReplay.Packing.read,eval_shift,eval]

private theorem quadratic_c2_full_z_read (t z : R) (T : Fin 7→Fin 4→Expr) (w : Fin 6→Fin 2→ZP) :
    quadraticC2ZRead z (fun j=>read t (quadraticC2FullExpr T w j))=
      -quadraticC2Sum (fun i=>t^(quadraticC2Shift i)*
        ((2*eval (w i 0) t)*quadraticC2ZRead z (fun j=>read t (quadraticC2WExpr T i j))+
          eval (w i 1) t*quadraticC2ZRead z
            (fun j=>read t (quadraticC2OmegaExpr (quadraticC2WExpr T i) j)))) := by
  simp only [quadraticC2ZRead,quadratic_c2_full_limb_read,quadraticC2Sum]
  ring

theorem quadratic_w0_c2_strict_circuit_read (t a z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (hz : z^4=10*z^2-1) (ha : z^3-9*z=2*a) :
    quadraticC2ZRead z (fun j=>read t (quadraticC2FullExpr (quadraticC2TExpr d p)
      quadraticW0C2StrictWeights j))=
      2*(quadraticScaledColumns t (1+a) (d:R) (quadraticTapeRead t z (p 0))
        (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))) 2).a := by
  let T:=quadraticC2TExpr d p
  let S:=quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))
  have same (i : Fin 6) :
      t^(quadraticC2Shift i)*
        ((2*eval (quadraticW0C2StrictWeights i 0) t)*
            quadraticC2ZRead z (fun j=>read t (quadraticC2WExpr T i j))+
          eval (quadraticW0C2StrictWeights i 1) t*
            quadraticC2ZRead z (fun j=>read t (quadraticC2OmegaExpr (quadraticC2WExpr T i) j)))=
      (2*quadraticR0PairWeight (quadraticR0StrictMatrix t) (quadraticW0LeftJ t a)
        (quadraticC2Pair i).1 (quadraticC2Pair i).2)*
        quadraticScaledW t S (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
    have hw : quadraticScaledW t S (quadraticC2Pair i).1 (quadraticC2Pair i).2=
        t^(quadraticC2Shift i)*quadraticC2ZRead z (fun j=>read t (quadraticC2WExpr T i j)) :=
      quadratic_c2_w_actual t z d p i
    rw [quadratic_c2_omega_z_read t z (quadraticC2WExpr T i) hz,ha,hw,
      quadratic_w0_c2_strict_weight_read t a i]
    ring
  rw [quadratic_c2_full_z_read,quadratic_w0_column2_strict_double,quadratic_c2_contract_pairs]
  exact congrArg (fun f : Fin 6→R=>-quadraticC2Sum f) (funext same)

theorem quadratic_w0_c2_strict_carry_read (t z : R) (nil : t^33=0)
    (paid : ∀ j : Fin 4,quadraticW0C2StrictCheck j=true) :
    quadraticC2ZRead z (fun j=>read t (quadraticC2FullExpr
      (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders) quadraticW0C2StrictWeights j))=
      quadraticTapeRead t z quadraticW0C2StrictRemainder := by
  have sh : eval (shift [1] 33) t=t^33 := by
    rw [eval_shift]
    simp [eval]
  have e (j : Fin 4) :
      read t (quadraticC2FullExpr
        (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders) quadraticW0C2StrictWeights j)=
        eval (quadraticW0C2StrictRemainder j) t := by
    have fit : equalCheck quadraticW0C2StrictBase
        (quadraticC2FullExpr (quadraticC2TExpr (quadraticW0Den:ℤ) quadraticW0PaidRemainders)
          quadraticW0C2StrictWeights j)
        (quadraticC2TargetExpr quadraticW0C2StrictRemainder quadraticW0C2StrictCarry j)=true := paid j
    have h := eq_of_packed t fit
    simpa only [quadraticC2TargetExpr,IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h
  simp only [quadraticC2ZRead,quadraticTapeRead,e]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
