module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawR2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Suffix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Middle
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RecordedBezout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! One measured suffix cell, for the literal center-two deck.
Only the unshifted signed head at suffix index zero is checked
modulo the degree-27 complement. The modulus root is explicit;
there is no claim about the rest of the row or the final minor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
open SmallProjectiveCubicCut IntegralWord
open NormalizedTable VerticalCenter2Middle VerticalCenter2Suffix
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

/-- Same exact packing injectivity, with short Horner carry blocks
to avoid linear kernel stack growth in the long witness lists. -/
def checkedModBlocks (B : ℕ) (p : ℤ) (e : Expr) (h r q c : List ZP) : Bool :=
  let x : ℤ := B
  decide (Packing.read x e=Chunked.readBlocks x r+
    (Chunked.readBlocks x h*Chunked.readBlocks x q+p*Chunked.readBlocks x c)) &&
  decide (Packing.bound e+(Chunked.weight r+
    (Chunked.weight h*Chunked.weight q+p.natAbs*Chunked.weight c))<B)

theorem read_mod_blocks {S : Type*} [CommRing S] (x : S)
    {B : ℕ} {p : ℤ} {e : Expr} {h r q c : List ZP}
    (root : IntegerPolyRootReplay.eval h.flatten x=0) (primeZero : (p:S)=0)
    (ok : checkedModBlocks B p e h r q c=true) :
    Packing.read x e=IntegerPolyRootReplay.eval r.flatten x := by
  let z : Expr := .plus (.atom r.flatten)
    (.plus (.times (.atom h.flatten) (.atom q.flatten)) (.coeff p (.atom c.flatten)))
  have parts:=Bool.and_eq_true_iff.mp ok
  have chk : equalCheck B e z=true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      simpa only [z,Packing.read,Chunked.values,Int.cast_id] using of_decide_eq_true parts.1
    · apply decide_eq_true
      simpa only [z,Packing.bound,Chunked.weights] using of_decide_eq_true parts.2
  simpa only [z,Packing.read,root,primeZero,zero_mul,add_zero] using eq_of_packed x chk

def r0Residue : ZP := [0,0,0,0,0,0,0,0,0,0,697,198,822,113,767,433,399,635,168,260,338,764,428,301,771,263]
private def r0Carry : ZP := [0,0,0,0,0,0,0,0,0,-4672,198331,37304,443744,245543,-179795,-278951,168052,1039184,-181893,124463,198366,-439100,67517,123171,-213485,332159,112498,592384,187642]
private theorem checked_r0 :
    equalCheck 281474976710656 (rawRExpr 0) (.plus (.atom r0Residue) (.coeff 1031 (.atom r0Carry)))=true := by
  decide

theorem actual_raw_R0_read {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) :
    archiveRawNormalizedR g (559:S) (2:S) 0=IntegerPolyRootReplay.eval r0Residue g := by
  rw [raw_R_expr_read f]
  simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g checked_r0


def r1Residue : ZP := [0,0,0,0,0,0,0,0,0,0,234,64,633,783,362,72,23,800,940,763,25,837,903,741,524,475]
private def r1Carry : ZP := [0,0,0,0,0,0,0,0,0,93532,-192092,-271096,-742937,-236733,323595,854598,154160,445581,445226,-348952,-207602,1077729,-349765,-205983,153682,-107442,103484,-508281,-187642]
private theorem checked_r1 :
    equalCheck 281474976710656 (rawRExpr 1) (.plus (.atom r1Residue) (.coeff 1031 (.atom r1Carry)))=true := by
  decide

theorem actual_raw_R1_read {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) :
    archiveRawNormalizedR g (559:S) (2:S) 1=IntegerPolyRootReplay.eval r1Residue g := by
  rw [raw_R_expr_read f]
  simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g checked_r1

def smallCoeffs (a : ZP) : ZP := a.map (fun c=>c%1031)

theorem eval_small_coeffs {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) (a : ZP) :
    IntegerPolyRootReplay.eval (smallCoeffs a) g=IntegerPolyRootReplay.eval a g := by
  induction a with
  | nil=>rfl
  | cons a p ih=>
    have e:=congrArg (Int.castRingHom S) (Int.emod_add_ediv_mul a 1031)
    have h : ((a%1031:ℤ):S)=(a:S) := by
      simpa only [Int.coe_castRingHom,Int.cast_add,Int.cast_mul,prime_int_zero f,mul_zero,add_zero] using e
    change ((a%1031:ℤ):S)+g*IntegerPolyRootReplay.eval (smallCoeffs p) g=
      (a:S)+g*IntegerPolyRootReplay.eval p g
    rw [h,ih]

def middleExpr (a b r : ZP) : Expr :=
  .plus (.times (.atom (smallCoeffs a)) (.atom r0Residue))
    (.times (.atom (smallCoeffs b)) (.atom r))

theorem read_middle_expr {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) (a b r : ZP) :
    Packing.read g (middleExpr a b r)=IntegerPolyRootReplay.eval a g*IntegerPolyRootReplay.eval r0Residue g+
      IntegerPolyRootReplay.eval b g*IntegerPolyRootReplay.eval r g := by
  simp only [middleExpr,Packing.read,eval_small_coeffs f]

def leftNExpr : Expr := middleExpr leftNA leftNB r2Residue
def leftDExpr : Expr := middleExpr leftDA leftDB r2Residue
def rightNExpr : Expr := middleExpr rightNA rightNB r1Residue
def rightDExpr : Expr := middleExpr rightDA rightDB r1Residue

theorem actual_middle_exprs {S : Type*} [CommRing S] (f : PointField→+*S) (g : S) :
    let p:=archiveRawReducedDeck g (559:S) (2:S)
    (p 3).x=Packing.read g leftNExpr ∧ (p 3).z=Packing.read g leftDExpr ∧
      (p 4).x=Packing.read g rightNExpr ∧ (p 4).z=Packing.read g rightDExpr := by
  let r:=archiveRawNormalizedR g (559:S) (2:S)
  have e0 : r 0=IntegerPolyRootReplay.eval r0Residue g := actual_raw_R0_read f g
  have e1 : r 1=IntegerPolyRootReplay.eval r1Residue g := actual_raw_R1_read f g
  have e2 : r 2=IntegerPolyRootReplay.eval r2Residue g := actual_raw_R2_read f g
  refine ⟨?_,?_,?_,?_⟩
  · change (reducedMiddle g (559:S) (2:S) r true).x=Packing.read g (middleExpr leftNA leftNB r2Residue)
    rw [leftN_read,read_middle_expr f,e0,e2]
  · change (reducedMiddle g (559:S) (2:S) r true).z=Packing.read g (middleExpr leftDA leftDB r2Residue)
    rw [leftD_read,read_middle_expr f,e0,e2]
  · change (reducedMiddle g (559:S) (2:S) r false).x=Packing.read g (middleExpr rightNA rightNB r1Residue)
    rw [rightN_read,read_middle_expr f,e0,e1]
  · change (reducedMiddle g (559:S) (2:S) r false).z=Packing.read g (middleExpr rightDA rightDB r1Residue)
    rw [rightD_read,read_middle_expr f,e0,e1]

private theorem h0Read {S : Type*} [CommRing S] (g : S) :
    signedArchiveFlow g (2:S) [] 0=322560*g^2 := by
  rw [signed_archive_head_basis g (2:S) 0 (by decide)]
  norm_num [mass,Nat.factorial]
  ring


private theorem h1Read {S : Type*} [CommRing S] (g : S) :
    signedArchiveFlow g (2:S) [] 1=161280*g^2 := by
  rw [signed_archive_head_basis g (2:S) 1 (by decide)]
  norm_num [mass,Nat.factorial]
  ring


private theorem h2Read {S : Type*} [CommRing S] (g : S) :
    signedArchiveFlow g (2:S) [] 2=53760*g^2 := by
  rw [signed_archive_head_basis g (2:S) 2 (by decide)]
  norm_num [mass,Nat.factorial]
  ring

def headSuffixFormula {S : Type*} [CommRing S] (g ln ld rn rd : S) : S :=
  g^2*(107520*ld*rd-161280*(ld*rn+ln*rd)+322560*ln*rn)

theorem read_head_suffix_zero {S : Type*} [CommRing S] (g : S) (p : Fin 6→Pair S) :
    readSuffix g p (signedArchiveFlow g (2:S) []) 0=
      headSuffixFormula g (p 3).x (p 3).z (p 4).x (p 4).z := by
  have e : readSuffix g p (signedArchiveFlow g (2:S) []) 0=
      twoMarks (p 3) (p 4) (signedArchiveFlow g (2:S) []) :=
    read_two_marks g _ _ [] _
  rw [e,twoMarks,h0Read,h1Read,h2Read,headSuffixFormula]
  ring

def headSuffixExpr (ln ld rn rd : Expr) : Expr :=
  .times (.times (.atom [0,1]) (.atom [0,1]))
    (.plus (.minus (.coeff 107520 (.times ld rd)) (.coeff 161280 (.plus (.times ld rn) (.times ln rd))))
      (.coeff 322560 (.times ln rn)))

theorem read_head_suffix_expr {S : Type*} [CommRing S] (g : S) (ln ld rn rd : Expr) :
    Packing.read g (headSuffixExpr ln ld rn rd)=
      headSuffixFormula g (Packing.read g ln) (Packing.read g ld) (Packing.read g rn) (Packing.read g rd) := by
  have e : IntegerPolyRootReplay.eval [0,1] g=g := by simp [IntegerPolyRootReplay.eval]
  simp only [headSuffixExpr,headSuffixFormula,Packing.read,e,Int.cast_ofNat,pow_two]
  ring

def head0Residue : List ZP := [
  [888,366,466,761,964,319],
  [405,468,474,467,1005,798],
  [237,629,284,135,428,800],
  [375,448,852,771,250,902],
  [698,972,246]
]
private def head0Quotient : List ZP := [
  [170,86,738,272,46,743],
  [694,744,835,816,826,154],
  [954,48,698,624,157,851],
  [137,464,139,757,583,981],
  [693,744,734,324,530,154],
  [367,744,896,663,544,770],
  [391,386,679,656,515,310],
  [391,980]
]
private def head0Carry : List ZP := [
  [-158,-174,-846,-807,-746,-1292],
  [-1422,-1884,-3000,-3195,-3175,-3415],
  [-3685,-3806,-4575,-5178,-5048,-5267],
  [-5608,-5580,-5662,-6358,-6236,-8400],
  [-7448,-8699,-7872,-18545432110410,-22440887884386,-52974595548831],
  [-13471645772726,52704029822813,321987678302076,749778717575175,1235531363122117,1907211501986753],
  [2690788169943793,3813251814565603,5006100517234410,6211940342098674,7473403750168872,8960783879154384],
  [10240614007549772,12040259574007980,13543898000416437,15416789940150656,16849495479142589,18530819543132644],
  [20096731010596317,21339851925301957,22584778699593253,22795149767533416,23435190288505620,23033608329479230],
  [22719537729968460,21941749779606994,21006380154218702,19806045025439572,18338913663518108,17223028186061239],
  [15288245274931502,13880944291945223,12406227634739294,10766184129865582,8982947313281130,7294017005785107],
  [5716384861840080,4116464777733770,3007400513214882,1920924389757279,1092961812275060,588023571233280],
  [250460083399680,71693146828800,35337757593600]
]

private theorem checked_head0 :
    checkedModBlocks 1208925819614629174706176 1031 (headSuffixExpr leftNExpr leftDExpr rightNExpr rightDExpr)
      VerticalCenter2Record.complementBlocks head0Residue head0Quotient head0Carry=true := by
  decide

/-- One actual shared suffix coordinate in any coefficient ring with
the supplied 1031 map and the explicitly recorded h₂-root relation. -/
theorem actual_head_suffix_zero_read {S : Type*} [CommRing S] (f : PointField→+*S) (g : S)
    (root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0) :
    readSuffix g (archiveRawReducedDeck g (559:S) (2:S)) (signedArchiveFlow g (2:S) []) 0=
      IntegerPolyRootReplay.eval head0Residue.flatten g := by
  have h:=read_mod_blocks g root (prime_int_zero f) checked_head0
  obtain ⟨lN,lD,rN,rD⟩:=actual_middle_exprs f g
  rw [read_head_suffix_zero,lN,lD,rN,rD]
  rwa [read_head_suffix_expr] at h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Coefficients
