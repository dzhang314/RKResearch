module

public import RKCert.ReviewedNative.IntegerChunkedBezout
public import Mathlib.Algebra.Group.Units.Defs

@[expose] public section

/-! A unit certificate for the recorded minor polynomial at a
root of the monic degree-27 complement. The actual archive
determinant read and actual tensor complement are not inputs
to this arithmetic check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Record
open IntegerPolyRootReplay

def complementBlocks : List ZP := [
  [953,571,702,531,31,70],
  [1026,837,827,907,8,694],
  [156,1025,412,525,530,1027],
  [785,268,646,305,1012,651],
  [474,425,88,1]]
def minorBlocks : List ZP := [
  [620,469,141,554,817,776],
  [18,646,805,254,51,665],
  [638,632,496,181,337,133],
  [15,222,509,888,760,300],
  [957,576,985]]
def inverseBlocks : List ZP := [
  [947,30,316,286,1012,227],
  [853,281,590,675,695,986],
  [36,161,831,602,289,509],
  [482,826,226,916,871,590],
  [658,710,859]]

def monicComplement : ZP := complementBlocks.flatten
def recordedMinor : ZP := minorBlocks.flatten
def inverse : ZP := inverseBlocks.flatten

private def multiplierBlocks : List ZP := [
  [588,469,916,214,871,796],
  [469,889,668,983,423,820],
  [1021,991,559,309,383,436],
  [396,618,1000,302,486,757],
  [95,336]]
private def carryBlocks : List ZP := [
  [1113,1208,1840,2156,3355,3432],
  [3420,5275,6146,6631,6410,8675],
  [7930,9660,9695,10630,9671,10332],
  [11833,12275,13009,12776,15303,13695],
  [14730,15456,17000,14796,14508,15093],
  [15004,13473,12223,11648,11143,10593],
  [9951,8985,7863,6988,7012,5966],
  [5907,5879,4826,5449,4333,4329],
  [3222,2099,1970,1187,821]]

private theorem checked :
    Chunked.check 1073741824 1031 minorBlocks inverseBlocks complementBlocks multiplierBlocks carryBlocks=true := by
  decide

private theorem recorded_bezout {R : Type*} [CommRing R] (x : R) :
    IntegerPolyRootReplay.eval recordedMinor x*IntegerPolyRootReplay.eval inverse x+
      IntegerPolyRootReplay.eval monicComplement x*IntegerPolyRootReplay.eval multiplierBlocks.flatten x=
      ((1031:ℤ):R)*IntegerPolyRootReplay.eval carryBlocks.flatten x+1 :=
  Chunked.correct x checked

theorem inverse_at_complement_root {R : Type*} [CommRing R] (x : R)
    (primeZero : (1031:R)=0) (root : IntegerPolyRootReplay.eval monicComplement x=0) :
    IntegerPolyRootReplay.eval recordedMinor x*IntegerPolyRootReplay.eval inverse x=1 := by
  have hz : ((1031:ℤ):R)=0 := by simpa only [Int.cast_ofNat] using primeZero
  have h := recorded_bezout x
  rw [root,zero_mul,add_zero,hz,zero_mul,zero_add] at h
  exact h

theorem recorded_minor_unit {R : Type*} [CommRing R] (x : R)
    (primeZero : (1031:R)=0) (root : IntegerPolyRootReplay.eval monicComplement x=0) :
    IsUnit (IntegerPolyRootReplay.eval recordedMinor x) :=
  isUnit_iff_exists_inv.mpr ⟨_,inverse_at_complement_root x primeZero root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Record
