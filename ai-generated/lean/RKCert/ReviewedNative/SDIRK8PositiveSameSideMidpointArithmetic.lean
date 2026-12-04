module

public import RKCert.ReviewedNative.SDIRK8PositiveSameSideMidpointData
public import RKCert.ReviewedNative.SDIRK8MarkedCellCCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellCNN
public import RKCert.ReviewedNative.SDIRK8MarkedCellCN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNC
public import RKCert.ReviewedNative.SDIRK8MarkedCellN
public import RKCert.ReviewedNative.SDIRK8MarkedCellNN
public import RKCert.ReviewedNative.SDIRK8RegularWordBilinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator

open ShiftedWords DepthEight.Accelerated DepthEight.MarkedCell RegularClock
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker RegularClock.KroneckerSource
open RegularClock.FrontClock

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def sharedCell (p : Cell) := panelC .y (fun j=>panelC .y (fun i=>.atom (p j i)))
private theorem shared_cell_read {R : Type*} [CommRing R] (g u : R) (p : Cell) :
    Kronecker.value g u (sharedCell p)=DepthEight.MarkedCell.value p g u u := by
  simp only [sharedCell,panelC,Kronecker.value,DepthEight.MarkedCell.value,panel]

def firstRawC := intC 2 ⊠ sharedCell dataCNN ⊟ sharedCell dataNN
def secondRawC := intC 4 ⊠ (sharedCell dataCCN ⊞ sharedCell dataCNC) ⊟
  intC 6 ⊠ sharedCell dataCN ⊟ intC 2 ⊠ sharedCell dataNC ⊞ intC 2 ⊠ sharedCell dataN

set_option maxRecDepth 2048 in
theorem first_monomial_check : check 7 (2^40) firstRawC
    (intC 2 ⊠ Split337.tensorCircuit firstData)=true := by decide

set_option maxRecDepth 2048 in
theorem second_monomial_check : check 7 (2^40) secondRawC
    (intC 4 ⊠ Split337.tensorCircuit secondData)=true := by decide

def positiveLeft : Circuit :=
  Split337.tensorCircuit carrierFactor ⊠ Split337.tensorCircuit Split337.carrierData ⊞
  Split337.tensorCircuit firstFactor ⊠ Split337.tensorCircuit firstData ⊞
  Split337.tensorCircuit secondFactor ⊠ Split337.tensorCircuit secondData

def positiveRight : Circuit := intC positiveCertificateConstant ⊠ powC (.atom [0,1]) 4

set_option maxRecDepth 2048 in
/-- The diagonal degree is at most 12; the direct coefficient bound is below 2^171. -/
theorem positive_identity_check : check 13 (2^172) positiveLeft positiveRight=true := by decide

open scoped Matrix

private theorem first_raw_read {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    2*DepthEight.MarkedCell.value dataCNN g u u-DepthEight.MarkedCell.value dataNN g u u=
      2*Split337.tensorRead g u firstData := by
  simpa only [firstRawC,shared_cell_read,Kronecker.value,intC_value,Int.cast_ofNat,
    Split337.tensorCircuit_read] using of_check g u first_monomial_check

private theorem second_raw_read {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    4*(DepthEight.MarkedCell.value dataCCN g u u+DepthEight.MarkedCell.value dataCNC g u u)-
      6*DepthEight.MarkedCell.value dataCN g u u-2*DepthEight.MarkedCell.value dataNC g u u+
      2*DepthEight.MarkedCell.value dataN g u u=4*Split337.tensorRead g u secondData := by
  simpa only [secondRawC,shared_cell_read,Kronecker.value,intC_value,Int.cast_ofNat,
    Split337.tensorCircuit_read] using of_check g u second_monomial_check

theorem positive_primitive_identity {R : Type*} [CommRing R] [Nontrivial R] (g u : R) :
    Split337.tensorRead g u carrierFactor*Split337.carrier g u+
      Split337.tensorRead g u firstFactor*Split337.tensorRead g u firstData+
      Split337.tensorRead g u secondFactor*Split337.tensorRead g u secondData=
      (positiveCertificateConstant:R)*g^4 := by
  simpa only [positiveLeft,positiveRight,Split337.tensorCircuit_read,Split337.carrier,
    Kronecker.value,intC_value,powC_value,IntegerPolyRootReplay.eval,Int.cast_zero,Int.cast_one,
    mul_zero,add_zero,mul_one,zero_add] using of_check g u positive_identity_check

variable {K : Type*} [Field K] [CharZero K]

/-- Recover the literal centered words without any division by a clock
or signed source. The physical support and reversal are separate. -/
theorem no_centered_pair_on_repeated {g u : K} (ng : g≠0) (D0 : Split337.carrier g u=0)
    (first : trace g (g*u) (g*u) [.mark (1/2),.hop g,.hop g]=0)
    (second : trace g (g*u) (g*u) [.mark (1/2),.mark (1/2),.hop g]+
      trace g (g*u) (g*u) [.mark (1/2),.hop g,.mark (1/2)]=0) : False := by
  have x0 := trace_mark g (g*u) (g*u) [] [.hop g,.hop g] (1/2)
  have x1 := trace_mark g (g*u) (g*u) [] [.mark (1/2),.hop g] (1/2)
  have x2 := trace_mark g (g*u) (g*u) [.mark 0] [.hop g] (1/2)
  have x3 := trace_mark g (g*u) (g*u) [] [.hop g,.mark (1/2)] (1/2)
  have x4 := trace_mark g (g*u) (g*u) [.mark 0,.hop g] [] (1/2)
  have x5 := trace_mark g (g*u) (g*u) [] [.hop g] (1/2)
  have x6 := trace_mark g (g*u) (g*u) [.hop g] [] (1/2)
  simp only [List.nil_append,List.cons_append,List.append_nil] at x0 x1 x2 x3 x4 x5 x6
  have a : g^6*(2*Split337.tensorRead g u firstData)=0 := by
    rw [←first_raw_read]
    linear_combination 80640*(first-x0)-2*cellCNN g u u+cellNN g u u
  have b : g^6*(4*Split337.tensorRead g u secondData)=0 := by
    rw [←second_raw_read]
    linear_combination 161280*(second-x1-x2-x3-x4)+80640*x5+80640*x6-
      4*cellCCN g u u-4*cellCNC g u u+6*cellCN g u u+2*cellNC g u u-2*cellN g u u
  have az : Split337.tensorRead g u firstData=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ ng))).resolve_left (by norm_num)
  have bz : Split337.tensorRead g u secondData=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (pow_ne_zero _ ng))).resolve_left (by norm_num)
  have f := positive_primitive_identity g u
  simp only [D0,az,bz,mul_zero,add_zero] at f
  exact (mul_ne_zero (Int.cast_ne_zero.mpr (by decide : positiveCertificateConstant≠0)) (pow_ne_zero _ ng)) f.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Accelerator
