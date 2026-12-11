module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2H2Link
import Mathlib.Tactic.Ring

@[expose] public section

/-! Original rank-one fits imply the exterior raw Segre gate
before specialization. A separate bounded carry identifies its
oriented center-two reduction with the same cubic and H₂.
This route does not read a generated tensor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open RegularClock SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.ReducedDeck
open NormalizedTable VerticalCenter2Coefficients
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing IntegerPolyRootReplay.QuadraticAffine
open _root_.RKResearch.Certified.PolynomialFourColumnGuard

def gateOf {R : Type*} [CommRing R] (r : Fin 4→R) : R :=
  r 0*r 3-r 1*r 2

def rawGate {R : Type*} [CommRing R] (g u v : R) : R :=
  gateOf (archiveRawNormalizedR g u v)

theorem raw_gate_map {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (g u v : R) :
    f (rawGate g u v)=rawGate (f g) (f u) (f v) := by
  simp [rawGate,gateOf,map_sub,map_mul,archive_raw_normalized_R_map]

theorem reduced_gate_scale {R : Type*} [CommRing R] (g u v : R) (r : Fin 4→R) :
    gateOf (reducedCofactors g u v r)=(g^2*rearGuard u*rearGuard v)*gateOf r := by
  simp [gateOf,reducedCofactors,undo,residualCofactors]
  ring

section Original
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_raw_gate_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (guard : ratioGuard g (F.t/g) (F.u/g)≠0) :
    rawGate g (F.t/g) (F.u/g)=0 := by
  let u:=F.t/g
  let v:=F.u/g
  let q:=archivePrimitiveCofactors g u v
  let a:=nodes A (F.spine.node 3)
  let d:=1-nodes A (F.spine.node 6)
  have fit:=actual_scaled_archive_cofactors F o lo ng hd (ratioGuard g u v)⁻¹
  change q 1=a*q 0 ∧ q 2=d*q 0 ∧ q 3=(a*d)*q 0 at fit
  obtain ⟨h1,h2,h3⟩:=fit
  have hq : q 0*q 3-q 1*q 2=0 := by rw [h1,h2,h3];ring
  have hz : gateOf (reducedCofactors g u v (archiveRawNormalizedR g u v))=0 := by
    rw [archive_raw_reduced_primitive g u v guard]
    change (g^2*q 0)*(g^2*q 3)-(g^2*q 1)*(g^2*q 2)=0
    calc
      _=(g^2)^2*(q 0*q 3-q 1*q 2):=by ring
      _=0:=by rw [hq,mul_zero]
  rw [reduced_gate_scale] at hz
  have live : g^2*rearGuard u*rearGuard v≠0 := by
    intro dead
    apply guard
    change ratioGuard g u v=0
    calc
      _=g^2*(g^2*rearGuard u*rearGuard v):=by unfold ratioGuard rearGuard;ring
      _=0:=by rw [dead,mul_zero]
  exact (mul_eq_zero.mp hz).resolve_left live

end Original

def r3Residue : ZP := [0,0,0,0,0,0,0,349,149,123,346,4,974,146,956,365,291,183,220,79,360,394,138,71,762,446]
private def r3Carry : ZP := [0,0,0,0,0,0,-123720,-60403,263089,82787,24156,299247,142610,-733616,-676690,-627240,-1178340,384295,445548,-138414,1056120,88659,86411,841805,767006,1024914,784257,459889,242285]

private theorem checked_r3 :
    equalCheck 281474976710656 (rawRExpr 3) (.plus (.atom r3Residue) (.coeff 1031 (.atom r3Carry)))=true := by
  decide

theorem actual_raw_R3_read {R : Type*} [CommRing R] (f : PointField→+*R) (g : R) :
    archiveRawNormalizedR g (559:R) (2:R) 3=IntegerPolyRootReplay.eval r3Residue g := by
  rw [raw_R_expr_read f]
  simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g checked_r3

/-- The literal unified vertical-section cubic at c=2. -/
def centerTwoCubic {R : Type*} [CommRing R] (u g : R) : R :=
  (111*u-268)+4*(357-147*u)*g+20*(36*u-96)*g^2+840*g^3

private def cubicData : ZP := [61781,-327264,400560,840]

private theorem cubic_data_read {R : Type*} [CommRing R] (g : R) :
    IntegerPolyRootReplay.eval cubicData g=centerTwoCubic (559:R) g := by
  simp [cubicData,IntegerPolyRootReplay.eval,centerTwoCubic]
  ring

private def gateExpr : Expr :=
  .minus (.times (.atom r0Residue) (.atom r3Residue)) (.times (.atom r1Residue) (.atom r2Residue))

private def factoredExpr : Expr :=
  .coeff 3284 (.times (.atom (IntegerPolyRootReplay.shift [1] 18))
    (.times (.atom cubicData) (.atom VerticalCenter2Record.monicComplement)))

private def gateCarry : List ZP := [
  [0,0,0,0,0,0],
  [0,0,0,0,0,0],
  [0,0,0,0,0,191],
  [-187539189,881060153,-758843538,-103797162,-349775443,-660834555],
  [-169907580,815415983,-599485390,-387069099,-113497748,-1287673539],
  [680105819,-924578898,786506041,-982040104,-85436546,-320564019],
  [238460230,-546195990,-852077553,269342531,-706153960,535943587],
  [-706678310,-422840839,-180803311,-451985230,-112374489,-1512884],
  [-3299,-203,-317]
]

private theorem checked_gate :
    checkedModBlocks 70368744177664 1031 (.minus gateExpr factoredExpr) [] [] [] gateCarry=true := by
  decide

theorem raw_gate_center_two_factor {R : Type*} [CommRing R] (f : PointField→+*R) (g : R) :
    rawGate g (559:R) (2:R)=(821:R)*g^6*
      (centerTwoCubic (559:R) g*semRead (f.comp orientedBase) g actualH2) := by
  have eq : Packing.read g gateExpr=Packing.read g factoredExpr := by
    have z:=read_mod_blocks g (by rfl) (prime_int_zero f) checked_gate
    exact sub_eq_zero.mp (by simpa only [Packing.read,List.flatten_nil,IntegerPolyRootReplay.eval] using z)
  calc
    _=Packing.read g gateExpr := by
      unfold rawGate gateOf
      rw [actual_raw_R0_read f,actual_raw_R1_read f,actual_raw_R2_read f,actual_raw_R3_read f]
      rfl
    _=Packing.read g factoredExpr := eq
    _=_ := by
      rw [actual_h2_recorded_read f g]
      simp only [factoredExpr,Packing.read,eval_shift,Chunked.eval_singleton_one,mul_one,cubic_data_read,Int.cast_ofNat]
      ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
