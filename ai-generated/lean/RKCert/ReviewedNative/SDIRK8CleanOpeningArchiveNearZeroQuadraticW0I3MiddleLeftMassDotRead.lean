module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassWeights
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassIngress
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftDotCircuit
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictCircuit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Reuse the unchanged rear N/W expression builder for the strict–mass
front weights. The generic prefix lemma uses only the named nilpotence
and carries no concrete tape check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.ExteriorPencil (Kernels)
open IntegerPolyRootReplay (ZP eval)
open IntegerPolyRootReplay.Packing (read data_eval)

def quadraticI3LeftDotWindowFit (width : ℕ) (code : Fin 6→List (ℤ×Fin 7))
    (d : ℤ) (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP)
    (rem : QuadraticTimeTapes) (j : Fin 4) : Prop :=
  (IntegerPolyRootReplay.Packing.data (quadraticI3LeftDotExpr code d p w j)).take width=rem j

section Ring
variable {R : Type*} [CommRing R]

theorem quadratic_I3_left_dot_window_read (t z : R) (width : ℕ)
    (d : ℤ) (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP)
    (code : Fin 6→List (ℤ×Fin 7)) (rem : QuadraticTimeTapes)
    (nil : t^width=0) (checked : ∀ j : Fin 4,quadraticI3LeftDotWindowFit width code d p w rem j) :
    quadraticTapeRead t z rem=quadraticC2ZRead z (fun j=>read t (quadraticI3LeftDotExpr code d p w j)) := by
  let s : QuadraticTimeTapes:=fun j=>IntegerPolyRootReplay.Packing.data (quadraticI3LeftDotExpr code d p w j)
  have fit : quadraticTapePrefix width s=rem := funext checked
  have e : quadraticTapeRead t z rem=quadraticTapeRead t z s := by
    rw [←fit]
    exact quadratic_tape_prefix_read_of_nil t z width s nil
  rw [e]
  simp only [quadraticTapeRead,quadraticC2ZRead,s,data_eval]

theorem quadratic_I3_left_mass_circuit_read (t u z : R) (d : ℤ) (p : Fin 6→QuadraticTimeTapes)
    (w : Fin 6→Fin 2→ZP) (code : Fin 6→List (ℤ×Fin 7)) (r : Kernels R) (hz : z^4=10*z^2-1)
    (weights : QuadraticI3LeftMassWeightFit t u z w)
    (rows : ∀ i : Fin 6,r (quadraticC2Pair i).1 (quadraticC2Pair i).2=
      t^(quadraticC2Shift i)*quadraticC2Linear (code i)
        (quadraticHomogeneousPowerTerms (d:R) (fun k=>quadraticTapeRead t z (p k)))) :
    quadraticC2ZRead z (fun j=>read t (quadraticI3LeftDotExpr code d p w j))=
      quadraticI3LeftMassPairDot t u r := by
  have term (i : Fin 6) :
      let s:=quadraticC2LinearExpr (code i) (quadraticC2TExpr d p)
      t^(quadraticC2Shift i)*(eval (w i 0) t*quadraticC2ZRead z (fun j=>read t (s j))+
          eval (w i 1) t*quadraticC2ZRead z (fun j=>read t (quadraticC2OmegaExpr s j)))=
        r (quadraticC2Pair i).1 (quadraticC2Pair i).2*
          quadraticI3LeftMassWeight t u (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
    dsimp only
    rw [quadratic_c2_omega_z_read t z _ hz,i3_left_dot_power_code,rows i,←weights i]
    ring
  rw [i3_left_dot_omega_sum,quadraticI3LeftMassPairDot,quadratic_c2_contract_pairs]
  exact congrArg quadraticC2Sum (funext term)

theorem quadratic_I3_left_mass_dots_of_window (t u z : R) (width : ℕ) (d : ℤ)
    (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP) (N W : QuadraticTimeTapes)
    (nil : t^width=0) (hz : z^4=10*z^2-1) (weights : QuadraticI3LeftMassWeightFit t u z w)
    (nfit : ∀ j : Fin 4,quadraticI3LeftDotWindowFit width quadraticI3LeftNCode d p w N j)
    (wfit : ∀ j : Fin 4,quadraticI3LeftDotWindowFit width quadraticC2WCode d p w W j) :
    quadraticTapeRead t z N=quadraticI3ScaledLeftMassClock t u (d:R) (fun k=>quadraticTapeRead t z (p k)) ∧
    quadraticTapeRead t z W=quadraticI3ScaledLeftMassWedge t u (d:R) (fun k=>quadraticTapeRead t z (p k)) := by
  let P:=fun k=>quadraticTapeRead t z (p k)
  constructor
  · rw [quadratic_I3_left_dot_window_read t z width d p w quadraticI3LeftNCode N nil nfit]
    exact quadratic_I3_left_mass_circuit_read t u z d p w quadraticI3LeftNCode
      (quadraticI3RearClockDeflated t (quadraticSharedPairs (d:R) P)) hz weights
      (quadratic_I3_left_dot_n_code_read t (d:R) P)
  · rw [quadratic_I3_left_dot_window_read t z width d p w quadraticC2WCode W nil wfit]
    exact quadratic_I3_left_mass_circuit_read t u z d p w quadraticC2WCode
      (quadraticScaledW t (quadraticSharedPairs (d:R) P)) hz weights
      (quadratic_c2_w_code_actual t (d:R) P)

end Ring

section Actual
open Polynomial
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil)

variable {K : Type*} [Field K] [CharZero K]

def QuadraticW0I3MiddleLeftMassDotFit (a b : K) (N W : QuadraticTimeTapes) : Prop :=
  let m:=i38JetMk K 15
  let t:=m X
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let d:=m (C (quadraticW0Den:K))
  let P:=quadraticW0I3LeftMassPower16 a b
  quadraticTapeRead t z N=quadraticI3ScaledLeftMassClock t u d P ∧
    quadraticTapeRead t z W=quadraticI3ScaledLeftMassWedge t u d P

theorem quadratic_W0_I3_left_mass_jet_quartic (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let z:=i38JetMk K 15 (C (a+b))
    z^4=10*z^2-1 := by
  let m:=i38JetMk K 15
  let z:=m (C (a+b))
  let f:=m.comp (C:K→+*K[X])
  have h:=biquad_modulus_vanishes a b ha hb
  have hz : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  change z^4=10*z^2-1
  have e:=congrArg f hz
  simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,f,RingHom.comp_apply,z] using e

theorem actual_quadratic_W0_I3_left_mass_dot_fit_of_window (a b : K) (ha : a^2=2) (hb : b^2=3)
    (w : Fin 6→Fin 2→ZP) (N W : QuadraticTimeTapes)
    (weights : let m:=i38JetMk K 15
      QuadraticI3LeftMassWeightFit (m X) (m (C (1+a))) (m (C (a+b))) w)
    (nfit : ∀ j : Fin 4,quadraticI3LeftDotWindowFit 16 quadraticI3LeftNCode (quadraticW0Den:ℤ)
      quadraticW0I3LeftMassPowerTape w N j)
    (wfit : ∀ j : Fin 4,quadraticI3LeftDotWindowFit 16 quadraticC2WCode (quadraticW0Den:ℤ)
      quadraticW0I3LeftMassPowerTape w W j) :
    QuadraticW0I3MiddleLeftMassDotFit a b N W := by
  let m:=i38JetMk K 15
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let u:=m (C (1+a))
  let f:=m.comp (C:K→+*K[X])
  have rel : z^4=10*z^2-1 := quadratic_W0_I3_left_mass_jet_quartic a b ha hb
  have nil : t^16=0 := i38_jet_mk_nil (K:=K) 15
  have d : ((quadraticW0Den:ℤ):I38JetQuotient K 15)=m (C (quadraticW0Den:K)) := by
    rw [Int.cast_natCast]
    change (quadraticW0Den:I38JetQuotient K 15)=f (quadraticW0Den:K)
    exact (map_natCast f quadraticW0Den).symm
  have e:=quadratic_I3_left_mass_dots_of_window t u z 16 (quadraticW0Den:ℤ)
    quadraticW0I3LeftMassPowerTape w N W nil rel weights nfit wfit
  rw [d] at e
  exact e

end Actual

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
