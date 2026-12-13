module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3RightDefectConcreteCircuit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightCoreIngress
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Checked field/quotient inputs for the two exact defect circuits.
The 16-slot q1 tape meets the raw 17-slot cut only after an outside X. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open IntegerPolyRootReplay (eval)
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

theorem quadratic_I3_defect_times_prefix {R : Type*} [CommRing R] (t z : R) (n : ℕ)
    (p : QuadraticTimeTapes) (nil : t^(n+1)=0) :
    t*quadraticTapeRead t z (quadraticTapePrefix n p)=t*quadraticTapeRead t z p := by
  have s (w : QuadraticTimeTapes) :
      quadraticTapeRead t z (fun j=>0::w j)=t*quadraticTapeRead t z w := by
    simp only [quadraticTapeRead,IntegerPolyRootReplay.eval,Int.cast_zero,zero_add]
    ring
  have h:=quadratic_tape_prefix_read_of_nil t z (n+1) (fun j=>0::p j) nil
  change quadraticTapeRead t z (fun j=>0::(quadraticTapePrefix n p) j)=
    quadraticTapeRead t z (fun j=>0::p j) at h
  simpa only [s] using h

section Actual
variable {K : Type*} [Field K] [CharZero K]

theorem actual_I3_defect_fixed_input (n : ℕ) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K n
    let z:=m (C (a+b))
    z^4=10*z^2-1 ∧ QuadraticI3OmegaHeadsFit (m (C (1+a))) (z^3-9*z) := by
  let m:=i38JetMk K n
  let f:=m.comp (C:K→+*K[X])
  have h:=biquad_modulus_vanishes a b ha hb
  have rel : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,
      eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  have omega : (a+b)^3-9*(a+b)=2*a := by
    rw [mul_comm (2:K) a]
    exact (div_eq_iff (show (2:K)≠0 by norm_num)).mp (quadratic_coordinates_read a b ha hb).1
  have e : (f (a+b))^4=10*(f (a+b))^2-1 := by
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat] using congrArg f rel
  have hA : (f a)^2=2 := by simpa only [map_pow,map_ofNat] using congrArg f ha
  have hO : (f (a+b))^3-9*f (a+b)=2*f a := by
    simpa only [map_pow,map_sub,map_mul,map_ofNat] using congrArg f omega
  change (f (a+b))^4=10*(f (a+b))^2-1 ∧
    QuadraticI3OmegaHeadsFit (f (1+a)) ((f (a+b))^3-9*f (a+b))
  rw [map_add f 1 a,map_one]
  exact ⟨e,quadratic_I3_left_heads_at_radical (f a) (f (a+b)) hA hO⟩

theorem actual_I3_defect_amps_prefix (n : ℕ) (hn : n+1≤33)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (j : Fin 3) :
    let m:=i38JetMk K n
    let z:=m (C (a+b))
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    i3DRead (m X) z (i3DEAmps (n+1) j)=
      (m (C (quadraticW0Den:K)))^3*quadraticI3FrontHeadAmps (m v) j := by
  let m:=i38JetMk K n
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let f:=m.comp (C:K→+*K[X])
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let d:=m (C (quadraticW0Den:K))
  have nil : t^(n+1)=0 := i38_jet_mk_nil (K:=K) n
  have read (k : ℕ) (p : QuadraticTimeTapes)
      (h : (X:K[X])^33∣C ((quadraticW0Den:K)^k)*v^k-quadraticTapeRead X (C (a+b)) p) :
      quadraticTapeRead t z (quadraticTapePrefix (n+1) p)=d^k*(m v)^k := by
    have eq : m (C ((quadraticW0Den:K)^k)*v^k)=m (quadraticTapeRead X (C (a+b)) p) :=
      (i38_jet_mk_eq_iff (n:=n) _ _).mpr (dvd_trans (pow_dvd_pow (X:K[X]) hn) h)
    rw [quadratic_tape_prefix_read_of_nil t z (n+1) p nil]
    rw [quadratic_tape_map] at eq
    simp only [map_mul,map_pow] at eq
    exact eq.symm
  have p0 : i3DRead t z (i3DEPower (n+1) 0)=d*m v := by
    change quadraticTapeRead t z (quadraticTapePrefix (n+1) quadraticW0Tape)=_
    rw [quadratic_tape_prefix_read_of_nil t z (n+1) _ nil]
    have e:=congrArg m (actual_quadratic_w0_tape_exact a b ha hb)
    rw [quadratic_tape_map,map_mul] at e
    exact e
  have p1 : i3DRead t z (i3DEPower (n+1) 1)=d^2*(m v)^2 :=
    read 2 quadraticW0SquareRemainder (actual_quadratic_w0_square_checked a b ha hb)
  have p2 : i3DRead t z (i3DEPower (n+1) 2)=d^3*(m v)^3 :=
    read 3 quadraticW0CubeRemainder (actual_quadratic_w0_cube_checked a b ha hb)
  have hD : (quadraticW0Den : I38JetQuotient K n)=d := (map_natCast f quadraticW0Den).symm
  change i3DRead t z (i3DEAmps (n+1) j)=d^3*quadraticI3FrontHeadAmps (m v) j
  rw [i3DE_amps_read,hD]
  exact quadratic_I3_defect_amps3_read d (m v) _ _ _ p0 p1 p2 j

theorem actual_I3_defect_Q0_prefix (n : ℕ) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K n
    let q:=quadraticW0StrippedPolynomial a b ha hb
    i3DRead (m X) (m (C (a+b))) (i3DEQ0 (n+1))=m (C (quadraticW0R0SmallDen:K))*m (q 0) := by
  let m:=i38JetMk K n
  have nil : (m (X:K[X]))^(n+1)=0 := i38_jet_mk_nil (K:=K) n
  change i3DRead (m X) (m (C (a+b))) (i3DEQ0 (n+1))=_
  rw [i3DE_q0_read,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
  have e:=congrArg m (quadratic_w0_r0_small_exact_read a b ha hb)
  rw [quadratic_tape_map,map_mul] at e
  exact e

private theorem i3D_qdiv_full_read (n : ℕ) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K n
    let q:=quadraticW0StrippedPolynomial a b ha hb
    13*quadraticTapeRead (m X) (m (C (a+b))) quadraticW0R1SmallTape=
      m (C (quadraticW0R0SmallDen:K))*m ((q 1).divX) := by
  let m:=i38JetMk K n
  have e:=congrArg m (quadratic_w0_i3_short_q1_exact a b ha hb)
  rw [map_mul,map_mul,map_ofNat,quadratic_tape_map] at e
  exact e

theorem actual_I3_defect_QDiv_prefix (n : ℕ) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K n
    let q:=quadraticW0StrippedPolynomial a b ha hb
    i3DRead (m X) (m (C (a+b))) (i3DEQDiv (n+1))=
      m (C (quadraticW0R0SmallDen:K))*m ((q 1).divX) := by
  let m:=i38JetMk K n
  have nil : (m (X:K[X]))^(n+1)=0 := i38_jet_mk_nil (K:=K) n
  change i3DRead (m X) (m (C (a+b))) (i3DEQDiv (n+1))=_
  rw [i3DE_qdiv_read,quadratic_tape_prefix_read_of_nil _ _ _ _ nil]
  exact i3D_qdiv_full_read n a b ha hb

theorem actual_I3_defect_shifted_QDiv_prefix (n : ℕ) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K n
    let q:=quadraticW0StrippedPolynomial a b ha hb
    m X*i3DRead (m X) (m (C (a+b))) (i3DEQDiv n)=m (C (quadraticW0R0SmallDen:K))*m (q 1) := by
  let m:=i38JetMk K n
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let l:=m (C (quadraticW0R0SmallDen:K))
  let q:=quadraticW0StrippedPolynomial a b ha hb
  have nil : t^(n+1)=0 := i38_jet_mk_nil (K:=K) n
  have zero : (q 1).coeff 0=0 := (actual_quadratic_W0_short_input_zeros a b ha hb).1
  have coeff:=X_mul_divX_add (q 1)
  rw [zero,map_zero,add_zero] at coeff
  have shift:=congrArg m coeff
  rw [map_mul] at shift
  have e:=i3D_qdiv_full_read n a b ha hb
  change t*i3DRead t z (i3DEQDiv n)=l*m (q 1)
  rw [i3DE_qdiv_read]
  calc
    t*(13*quadraticTapeRead t z (quadraticTapePrefix n quadraticW0R1SmallTape))=
        13*(t*quadraticTapeRead t z (quadraticTapePrefix n quadraticW0R1SmallTape)) := by ring
    _=13*(t*quadraticTapeRead t z quadraticW0R1SmallTape) := by
      rw [quadratic_I3_defect_times_prefix t z n _ nil]
    _=l*m (q 1) := by
      rw [←shift,show (13: I38JetQuotient K n)*(t*quadraticTapeRead t z quadraticW0R1SmallTape)=
        t*(13*quadraticTapeRead t z quadraticW0R1SmallTape) by ring,e]
      ring

end Actual
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
