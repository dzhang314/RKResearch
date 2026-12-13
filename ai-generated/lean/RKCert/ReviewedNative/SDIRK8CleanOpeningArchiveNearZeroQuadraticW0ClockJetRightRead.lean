module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetSyzygy
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2FactorBankChecked
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import RKCert.ReviewedNative.ValuationMonicTimeJetModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first reusable arithmetic checkpoint for the literal clock
jet: the right factor d·Q₂−Affine·Q₀, observed in the existing
width-21 ring. This file only exposes its reads and selected check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial MonicCoefficientModel
open IntegerPolyRootReplay (ZP shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)
open VerticalHistorical (i38JetTail i38_jet_modulus)

def quadraticW0ClockJetRightAffine : QuadraticTimeTapes :=
  quadraticTapePrefix 21 quadraticW0R2AffineLiteral

def quadraticW0ClockJetRightZero : QuadraticTimeTapes :=
  quadraticTapePrefix 21 quadraticW0R0SmallTape

def quadraticW0ClockJetRightTwo : QuadraticTimeTapes :=
  quadraticTapePrefix 21 quadraticW0R2SmallTape

def quadraticW0ClockJetRightExpr (j : Fin 4) : Expr :=
  .minus (.coeff ((quadraticW0Den:ℤ)*13) (.atom (quadraticW0ClockJetRightTwo j)))
    (quadraticTapeProductExpr quadraticW0ClockJetRightAffine quadraticW0ClockJetRightZero j)

theorem quadratic_w0_clock_jet_right_one_fold :
    quadraticW0ClockJetRightExpr 1=
      .minus (.coeff ((quadraticW0Den:ℤ)*13) (.atom (quadraticW0ClockJetRightTwo 1)))
        (.minus (quadraticRawTapeProduct quadraticW0ClockJetRightAffine quadraticW0ClockJetRightZero 1)
          (quadraticRawTapeProduct quadraticW0ClockJetRightAffine quadraticW0ClockJetRightZero 5)) := rfl

def quadraticW0ClockJetRightOneCheck (base : ℕ) (rem high : ZP) : Bool :=
  equalCheck base (quadraticW0ClockJetRightExpr 1)
    (.plus (.atom rem) (.times (.atom (shift [1] 21)) (.atom high)))

section Read
variable {R : Type*} [CommRing R]

private theorem clock_jet_right_expr_read (t : R) (j : Fin 4) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr j)=
      ((quadraticW0Den:R)*13)*IntegerPolyRootReplay.eval (quadraticW0ClockJetRightTwo j) t-
        IntegerPolyRootReplay.Packing.read t
          (quadraticTapeProductExpr quadraticW0ClockJetRightAffine quadraticW0ClockJetRightZero j) := by
  simp only [quadraticW0ClockJetRightExpr,IntegerPolyRootReplay.Packing.read,
    Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]

theorem quadratic_w0_clock_jet_right_factor_read (t z : R) (rel : z^4=10*z^2-1) :
    (quadraticW0Den:R)*(quadraticW0I3IncidenceOpeningQ 21 t z 2)-
      quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*
        (quadraticW0I3IncidenceOpeningQ 21 t z 0)=
      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 0)+
      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 1)*z+
      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 2)*z^2+
      IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 3)*z^3 := by
  have read : quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)=
      quadraticTapeRead t z quadraticW0ClockJetRightAffine := by
    rw [quadraticW0ClockJetRightAffine,quadratic_w0_r2_affine_literal_eq]
  change (quadraticW0Den:R)*(13*quadraticTapeRead t z quadraticW0ClockJetRightTwo)-
    quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*
      quadraticTapeRead t z quadraticW0ClockJetRightZero=_
  rw [read,reduced_product_read t z rel quadraticW0ClockJetRightAffine quadraticW0ClockJetRightZero]
  simp only [clock_jet_right_expr_read,quadraticTapeRead]
  ring

theorem quadratic_w0_clock_jet_right_one_carry (t : R) (base : ℕ) (rem high : ZP)
    (nil : t^21=0) (check : quadraticW0ClockJetRightOneCheck base rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetRightExpr 1)=IntegerPolyRootReplay.eval rem t := by
  have sh : IntegerPolyRootReplay.eval (shift [1] 21) t=t^21 := by
    rw [eval_shift]
    simp [IntegerPolyRootReplay.eval]
  have h : equalCheck base (quadraticW0ClockJetRightExpr 1)
      (.plus (.atom rem) (.times (.atom (shift [1] 21)) (.atom high)))=true := check
  have e:=eq_of_packed t h
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using e

end Read

private theorem clock_jet_int_radical_base :
    let r : QuadraticI3FinalIntRadical:=MonicCoefficientModel.generator
    r^4=10*r^2-1 := by
  let r : QuadraticI3FinalIntRadical:=MonicCoefficientModel.generator
  let M:=MonicCoefficientModel.modulus quadraticI3FinalIntTail
  have m : M=(X:ℤ[X])^4-(10*X^2-1) := by
    unfold M MonicCoefficientModel.modulus MonicCoefficientModel.coefficientPoly
    rw [Fin.sum_univ_four]
    norm_num [quadraticI3FinalIntTail,Fin.val_ofNat]
    ring
  have h : ((X:ℤ[X])^4-(10*X^2-1)).eval₂ (AdjoinRoot.of M) (AdjoinRoot.root M)=0 := by
    rw [←m]
    exact AdjoinRoot.eval₂_root M
  have e : (AdjoinRoot.root M)^4=10*(AdjoinRoot.root M)^2-1 :=
    sub_eq_zero.mp (by simpa only [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,
      eval₂_one,map_ofNat] using h)
  change r^4=10*r^2-1
  apply MonicCoefficientModel.toAdjoinRoot_injective
  simpa only [r,map_pow,map_mul,map_sub,map_one,map_ofNat,MonicCoefficientModel.toAdjoinRoot_generator] using e

theorem quadratic_w0_clock_jet_int_time_nil :
    (quadraticI3FinalIntTime 20)^21=0 := by
  let A:=QuadraticI3FinalIntRadical
  let T:=MonicCoefficientModel.modulus (i38JetTail A 20)
  let f:=MonicCoefficientModel.toAdjoinRoot (m:=i38JetTail A 20)
  have h : f (quadraticI3FinalIntTime 20)=AdjoinRoot.root T :=
    MonicCoefficientModel.toAdjoinRoot_generator
  have hT : (X:A[X])^21=T := (i38_jet_modulus (A:=A) 20).symm
  apply MonicCoefficientModel.toAdjoinRoot_injective (m:=i38JetTail A 20)
  change f ((quadraticI3FinalIntTime 20)^21)=f 0
  rw [map_pow,map_zero,h]
  calc
    _=AdjoinRoot.mk T ((X:A[X])^21) := by rw [map_pow,AdjoinRoot.mk_X]
    _=AdjoinRoot.mk T T := congrArg (AdjoinRoot.mk T) hT
    _=0 := AdjoinRoot.mk_self

theorem quadratic_w0_clock_jet_int_radical :
    (quadraticI3FinalIntRad 20)^4=10*(quadraticI3FinalIntRad 20)^2-1 := by
  let A:=QuadraticI3FinalIntRadical
  let r : A:=MonicCoefficientModel.generator
  let T:=MonicCoefficientModel.modulus (i38JetTail A 20)
  let f:=MonicCoefficientModel.toAdjoinRoot (m:=i38JetTail A 20)
  have h : f (quadraticI3FinalIntRad 20)=AdjoinRoot.of T r :=
    MonicCoefficientModel.toAdjoinRoot_constant r
  have base : r^4=10*r^2-1 := clock_jet_int_radical_base
  have e:=congrArg (AdjoinRoot.of T) base
  apply MonicCoefficientModel.toAdjoinRoot_injective (m:=i38JetTail A 20)
  change f ((quadraticI3FinalIntRad 20)^4)=f (10*(quadraticI3FinalIntRad 20)^2-1)
  simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,h] using e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
