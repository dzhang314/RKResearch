module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftLimbOne
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Both left-x dot arms use the same six signed, affine front
weights. The wedge uses the existing W code. The clock code
only changes the six linear combinations of the paid powers. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.ExteriorPencil (Kernels)
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr read data_eval)

def quadraticI3LeftNCode : Fin 6→List (ℤ×Fin 7) :=
  ![quadraticC2WCode 0,
    [(16,6),(-56,5),(56,4),(-16,3)],
    [(-12,6),(60,5),(-108,4),(84,3),(-24,2)],
    [(-36,6),(168,5),(-256,4),(140,3),(-24,2)],
    [(32,6),(-196,5),(456,4),(-500,3),(256,2),(-48,1)],
    [(-20,6),(148,5),(-440,4),(676,3),(-572,2),(256,1),(-48,0)]]

def quadraticI3LeftDotExpr (code : Fin 6→List (ℤ×Fin 7)) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (j : Fin 4) : Expr :=
  quadraticC2ExprSum (fun i=>
    let s:=quadraticC2LinearExpr (code i) (quadraticC2TExpr d p)
    .times (.atom (shift [1] (quadraticC2Shift i)))
      (.plus (.times (.atom (w i 0)) (s j)) (.times (.atom (w i 1)) (quadraticC2OmegaExpr s j))))

def quadraticI3LeftDotPrefixFit (code : Fin 6→List (ℤ×Fin 7)) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (rem : QuadraticTimeTapes) (j : Fin 4) : Prop :=
  (IntegerPolyRootReplay.Packing.data (quadraticI3LeftDotExpr code d p w j)).take 15=rem j

variable {R : Type*} [CommRing R]

def QuadraticI3LeftWeightFit (t u z : R) (w : Fin 6→Fin 2→ZP) : Prop :=
  ∀ i : Fin 6,eval (w i 0) t+(z^3-9*z)*eval (w i 1) t=
    quadraticI3LeftFrontWeight t u (quadraticC2Pair i).1 (quadraticC2Pair i).2

theorem quadratic_I3_left_dot_n_code_read (t d : R) (p : Fin 6→R) (i : Fin 6) :
    quadraticI3RearClockDeflated t (quadraticSharedPairs d p) (quadraticC2Pair i).1 (quadraticC2Pair i).2=
      t^(quadraticC2Shift i)*quadraticC2Linear (quadraticI3LeftNCode i) (quadraticHomogeneousPowerTerms d p) := by
  fin_cases i <;>
    simp [quadraticI3LeftNCode,quadraticC2WCode,quadraticC2Shift,quadraticC2Pair,
      quadraticC2Linear,quadraticI3RearClockDeflated,quadraticSharedPairs,quadraticSkew] <;> ring

private theorem i3_left_dot_limb_eval (t : R) (code : Fin 6→List (ℤ×Fin 7)) (d : ℤ)
    (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP) (j : Fin 4) :
    read t (quadraticI3LeftDotExpr code d p w j)=
      quadraticC2Sum (fun i=>
        let s:=quadraticC2LinearExpr (code i) (quadraticC2TExpr d p)
        t^(quadraticC2Shift i)*(eval (w i 0) t*read t (s j)+
          eval (w i 1) t*read t (quadraticC2OmegaExpr s j))) := by
  simp [quadraticI3LeftDotExpr,quadraticC2ExprSum,quadraticC2Sum,IntegerPolyRootReplay.Packing.read,
    eval_shift,IntegerPolyRootReplay.eval]

private theorem i3_left_dot_omega_sum (t z : R) (code : Fin 6→List (ℤ×Fin 7)) (d : ℤ)
    (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP) :
    quadraticC2ZRead z (fun j=>read t (quadraticI3LeftDotExpr code d p w j))=
      quadraticC2Sum (fun i=>
        let s:=quadraticC2LinearExpr (code i) (quadraticC2TExpr d p)
        t^(quadraticC2Shift i)*(
          eval (w i 0) t*quadraticC2ZRead z (fun j=>read t (s j))+
          eval (w i 1) t*quadraticC2ZRead z (fun j=>read t (quadraticC2OmegaExpr s j)))) := by
  simp only [quadraticC2ZRead,quadraticC2Sum,i3_left_dot_limb_eval]
  ring

private theorem i3_left_dot_power_code (t z : R) (c : List (ℤ×Fin 7)) (d : ℤ)
    (p : Fin 6→QuadraticTimeTapes) :
    quadraticC2ZRead z (fun j=>read t (quadraticC2LinearExpr c (quadraticC2TExpr d p) j))=
      quadraticC2Linear c (quadraticHomogeneousPowerTerms (d:R) (fun i=>quadraticTapeRead t z (p i))) := by
  rw [show (fun j=>read t (quadraticC2LinearExpr c (quadraticC2TExpr d p) j))=
      (fun j=>quadraticC2Linear c (fun i=>read t (quadraticC2TExpr d p i j))) from
      funext (quadratic_c2_linear_expr_read t c (quadraticC2TExpr d p))]
  rw [quadratic_c2_linear_z_read]
  exact congrArg (quadraticC2Linear c) (funext (quadratic_c2_t_z_read t z d p))

theorem quadratic_I3_left_dot_circuit_read (t u z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (code : Fin 6→List (ℤ×Fin 7)) (r : Kernels R) (hz : z^4=10*z^2-1)
    (weights : QuadraticI3LeftWeightFit t u z w)
    (rows : ∀ i : Fin 6,r (quadraticC2Pair i).1 (quadraticC2Pair i).2=
      t^(quadraticC2Shift i)*quadraticC2Linear (code i)
        (quadraticHomogeneousPowerTerms (d:R) (fun k=>quadraticTapeRead t z (p k)))) :
    quadraticC2ZRead z (fun j=>read t (quadraticI3LeftDotExpr code d p w j))=
      quadraticI3LeftPairDot t u r := by
  have term (i : Fin 6) :
      let s:=quadraticC2LinearExpr (code i) (quadraticC2TExpr d p)
      t^(quadraticC2Shift i)*(eval (w i 0) t*quadraticC2ZRead z (fun j=>read t (s j))+
          eval (w i 1) t*quadraticC2ZRead z (fun j=>read t (quadraticC2OmegaExpr s j)))=
        r (quadraticC2Pair i).1 (quadraticC2Pair i).2*
          quadraticI3LeftFrontWeight t u (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
    dsimp only
    rw [quadratic_c2_omega_z_read t z _ hz,i3_left_dot_power_code,rows i,←weights i]
    ring
  rw [i3_left_dot_omega_sum,quadraticI3LeftPairDot,quadratic_c2_contract_pairs]
  exact congrArg quadraticC2Sum (funext term)

theorem quadratic_I3_left_dot_prefix_read (t z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (code : Fin 6→List (ℤ×Fin 7)) (rem : QuadraticTimeTapes)
    (nil : t^15=0) (checked : ∀ j : Fin 4,quadraticI3LeftDotPrefixFit code d p w rem j) :
    quadraticTapeRead t z rem=quadraticC2ZRead z (fun j=>read t (quadraticI3LeftDotExpr code d p w j)) := by
  let a : QuadraticTimeTapes:=fun j=>IntegerPolyRootReplay.Packing.data (quadraticI3LeftDotExpr code d p w j)
  have ha : quadraticTapePrefix 15 a=rem := funext checked
  have e : quadraticTapeRead t z rem=quadraticTapeRead t z a := by
    rw [←ha]
    exact quadratic_tape_prefix_read_of_nil t z 15 a nil
  rw [e]
  simp only [quadraticTapeRead,quadraticC2ZRead,a,data_eval]

theorem quadratic_I3_left_dots_of_prefix (t u z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (N W : QuadraticTimeTapes) (nil : t^15=0) (hz : z^4=10*z^2-1)
    (weights : QuadraticI3LeftWeightFit t u z w)
    (nfit : ∀ j : Fin 4,quadraticI3LeftDotPrefixFit quadraticI3LeftNCode d p w N j)
    (wfit : ∀ j : Fin 4,quadraticI3LeftDotPrefixFit quadraticC2WCode d p w W j) :
    quadraticTapeRead t z N=quadraticI3ScaledLeftClock t u (d:R) (fun k=>quadraticTapeRead t z (p k)) ∧
    quadraticTapeRead t z W=quadraticI3ScaledLeftWedge t u (d:R) (fun k=>quadraticTapeRead t z (p k)) := by
  let P:=fun k=>quadraticTapeRead t z (p k)
  constructor
  · rw [quadratic_I3_left_dot_prefix_read t z d p w quadraticI3LeftNCode N nil nfit]
    exact quadratic_I3_left_dot_circuit_read t u z d p w quadraticI3LeftNCode
      (quadraticI3RearClockDeflated t (quadraticSharedPairs (d:R) P)) hz weights
      (quadratic_I3_left_dot_n_code_read t (d:R) P)
  · rw [quadratic_I3_left_dot_prefix_read t z d p w quadraticC2WCode W nil wfit]
    exact quadratic_I3_left_dot_circuit_read t u z d p w quadraticC2WCode
      (quadraticScaledW t (quadraticSharedPairs (d:R) P)) hz weights
      (quadratic_c2_w_code_actual t (d:R) P)

section Actual
open Polynomial
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_I3_left_dot_fit_of_prefix (a b : K) (ha : a^2=2) (hb : b^2=3)
    (w : Fin 6→Fin 2→ZP) (N W : QuadraticTimeTapes)
    (weights : let m:=i38JetMk K 14
      QuadraticI3LeftWeightFit (m X) (m (C (1+a))) (m (C (a+b))) w)
    (nfit : ∀ j : Fin 4,quadraticI3LeftDotPrefixFit quadraticI3LeftNCode (quadraticW0Den:ℤ)
      quadraticW0I3LeftPowerTape w N j)
    (wfit : ∀ j : Fin 4,quadraticI3LeftDotPrefixFit quadraticC2WCode (quadraticW0Den:ℤ)
      quadraticW0I3LeftPowerTape w W j) :
    QuadraticW0I3MiddleLeftDotFit a b N W := by
  let m:=i38JetMk K 14
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let f:=m.comp (C:K→+*K[X])
  have h:=biquad_modulus_vanishes a b ha hb
  have hz : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  have rel : z^4=10*z^2-1 := by
    have e:=congrArg f hz
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply,z] using e
  have nil : t^15=0 := i38_jet_mk_nil (K:=K) 14
  have d : ((quadraticW0Den:ℤ):I38JetQuotient K 14)=m (C (quadraticW0Den:K)) := by
    rw [Int.cast_natCast]
    change (quadraticW0Den:I38JetQuotient K 14)=f (quadraticW0Den:K)
    exact (map_natCast f quadraticW0Den).symm
  have e:=quadratic_I3_left_dots_of_prefix t u z (quadraticW0Den:ℤ) quadraticW0I3LeftPowerTape
    w N W nil rel weights nfit wfit
  rw [d] at e
  exact e

end Actual

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
