module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power4
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power5
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0Power6

@[expose] public section

/-! Bind all six already paid data tapes to the same actual
literal W=0 jet and denominator, only in the 33-slot quotient.
No tape, column, determinant or raw power is recomputed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open VerticalHistorical (I38JetQuotient i38JetMk i38_jet_mk_eq_iff)

def quadraticW0PaidRemainders : Fin 6→QuadraticTimeTapes :=
  ![quadraticW0Tape,quadraticW0SquareRemainder,quadraticW0CubeRemainder,
    quadraticW0Power4Remainder,quadraticW0Power5Remainder,quadraticW0Power6Remainder]

noncomputable def quadraticW0PaidPowerBank {K : Type*} [Field K] (a b : K) :
    Fin 6→I38JetQuotient K 32 :=
  fun i=>quadraticTapeRead (i38JetMk K 32 X) (i38JetMk K 32 (C (a+b)))
    (quadraticW0PaidRemainders i)

theorem actual_quadratic_w0_paid_power_bank {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticSharedPowerFit (i38JetMk K 32 (C (quadraticW0Den:K)))
      (i38JetMk K 32 (quadraticJetCentre b (quadraticLiteralJet a b)))
      (quadraticW0PaidPowerBank a b) := by
  let m:=i38JetMk K 32
  let d:=m (C (quadraticW0Den:K))
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  have read (k : ℕ) (p : QuadraticTimeTapes)
      (h : (X:K[X])^33∣C ((quadraticW0Den:K)^k)*v^k-quadraticTapeRead (X:K[X]) (C (a+b)) p) :
      quadraticTapeRead (m X) (m (C (a+b))) p=d^k*(m v)^k := by
    have e : m (C ((quadraticW0Den:K)^k)*v^k)=
        m (quadraticTapeRead (X:K[X]) (C (a+b)) p) :=
      (i38_jet_mk_eq_iff (n:=32) _ _).mpr h
    calc
      _=m (quadraticTapeRead (X:K[X]) (C (a+b)) p) := (quadratic_tape_map m X (C (a+b)) p).symm
      _=_ := e.symm
      _=_ := by simp only [map_mul,map_pow,d]
  constructor
  · change quadraticTapeRead (m X) (m (C (a+b))) quadraticW0Tape=d*(m v)
    have base : quadraticTapeRead (X:K[X]) (C (a+b)) quadraticW0Tape=C (quadraticW0Den:K)*v :=
      actual_quadratic_w0_tape_exact a b ha hb
    calc
      _=m (quadraticTapeRead (X:K[X]) (C (a+b)) quadraticW0Tape) :=
        (quadratic_tape_map m X (C (a+b)) quadraticW0Tape).symm
      _=_ := by simp only [base,map_mul,d]
  · exact read 2 quadraticW0SquareRemainder (actual_quadratic_w0_square_checked a b ha hb)
  · exact read 3 quadraticW0CubeRemainder (actual_quadratic_w0_cube_checked a b ha hb)
  · exact read 4 quadraticW0Power4Remainder (actual_quadratic_w0_power4_checked a b ha hb)
  · exact read 5 quadraticW0Power5Remainder (actual_quadratic_w0_power5_checked a b ha hb)
  · exact read 6 quadraticW0Power6Remainder (actual_quadratic_w0_power6_checked a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
