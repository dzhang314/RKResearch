module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveSectionMap
public import RKCert.ReviewedNative.IntegerFixedFirstCircuit
import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite check of the first raw cofactor only. The integer
carry disappears modulo 1031; the guard has not been canceled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker Polynomial
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ConstantColumns

def q0Coeffs : ZP := [795, 535, 736, 939, 198, 96, 303, 745, 858, 342, 25, 599, 138]

def q0Carry : ZP :=
  [0, 0, 0, -13077729957530278951812388257997654592440408150378026538703309402184, -22398631513732497272176215018718320907057569538447741494153506507316, 243258261655481010187858736091904382388772650912590232475743579601332, 575574411057700941768780331748301087714653355007149285271344450332940, -2011741055073814097241284379281333418676594476553471690584091143945768, -6198158727608431109182562004350386707318778634734273459710859175192808, 13882635974806208236501495175015447883097187137383593616356633676483612, 27021464643550142458960764352948602788359124716075488095650175664541140, -68873200284156027060582668208978814219445871919913319184225073601657348, -25412020806446372148181627372551204197661135119537959922359872910019028, 157491845315195932243785203564149479772899560759715918275580181292956668, -87934660625341121157861422101877625651107232800842855170693319812825492, -90612571017925660211167964765476120607061345492900904548798198013973652, 131663506632832419269993587543186269443412616719756189513200698606530708, -59189563042151815107094866404193815891783984401177692036719292988933740, 9389106681076619506338694136846011310682525484498372762588787192010936]

def rawBase : ℕ := 7588550360256754183279148073529370729071901715047420004889892225542594864082845696

def guardExpr : Packing.Expr :=
  .coeff (559^3*558^2*557) (.atom [0, 0, 0, -2, 5, -4, 1])

def actualQ0Expr : Packing.Expr :=
  fixedFirst 1 (archiveRawQCircuit 559 0)

def compareQ0Expr : Packing.Expr :=
  .plus (.times guardExpr (.atom q0Coeffs)) (.coeff 1031 (.atom q0Carry))

set_option maxRecDepth 2048 in
theorem raw_q0_check : Packing.equalCheck rawBase actualQ0Expr compareQ0Expr=true := by decide

theorem archive_raw_Q0_g1_fit :
    archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 X 0=
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) X *
        IntegerPolyRootReplay.eval q0Coeffs (X:(ZMod 1031)[X]) := by
  let x : (ZMod 1031)[X] := X
  have checked := Packing.eq_of_packed x raw_q0_check
  have lhs : Packing.read x actualQ0Expr =
      archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 x 0 := by
    simpa only [actualQ0Expr,fixedFirst_value,Int.cast_one,x] using
      (archive_raw_Q_circuit_g1_1031 (0:Fin 4)).symm
  have hguard : Packing.read x guardExpr =
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) x := by
    rw [C_1,C_ofNat]
    simp only [guardExpr,Packing.read,IntegerPolyRootReplay.eval,
      Int.cast_mul,Int.cast_pow,Int.cast_zero,Int.cast_ofNat,Int.cast_neg,
      mul_zero,add_zero,zero_add,archiveSectionGuard,rearGuard]
    ring
  have p0 : (1031:(ZMod 1031)[X])=0 := by
    calc
      _ = C (1031:ZMod 1031) := by rw [map_ofNat]
      _ = 0 := by rw [show (1031:ZMod 1031)=0 by decide,map_zero]
  have rhs : Packing.read x compareQ0Expr =
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) x *
        IntegerPolyRootReplay.eval q0Coeffs x := by
    change Packing.read x guardExpr * IntegerPolyRootReplay.eval q0Coeffs x +
      ((1031:ℤ): (ZMod 1031)[X])*IntegerPolyRootReplay.eval q0Carry x=_
    rw [hguard,Int.cast_ofNat,p0,zero_mul,add_zero]
  exact lhs.symm.trans (checked.trans rhs)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
