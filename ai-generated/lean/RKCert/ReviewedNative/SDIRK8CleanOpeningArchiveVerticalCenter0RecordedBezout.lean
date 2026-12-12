module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0H0Data
public import RKCert.ReviewedNative.IntegerChunkedBezout
public import Mathlib.Algebra.Group.Units.Defs

@[expose] public section

/-! A Bézout certificate for the separately recorded center-zero
minor at a root of the already specified monic h₀. This module does not
identify the recorded polynomial with the actual omitted minor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Record
open IntegerPolyRootReplay

def minorBlocks : List ZP := [
  [829,203,370,424,179,50],
  [51,182,946,507,939,562],
  [1023,930,906,858,148,119],
  [403,869,904,615,897,92],
  [77,807,556]]

def inverseBlocks : List ZP := [
  [683,834,417,765,239,793],
  [842,215,970,317,346,309],
  [791,170,541,162,359,237],
  [349,1010,835,382,987,309],
  [224,795,28]]

def recordedMinor : ZP := minorBlocks.flatten
def inverse : ZP := inverseBlocks.flatten

private def multiplierBlocks : List ZP := [
  [597,240,259,580,851,713],
  [540,887,208,586,516,366],
  [274,794,916,887,104,124],
  [151,339,442,1002,415,558],
  [664,928]]

private def signedCarry : ZP :=
  (IntegerPolyRootReplay.sub
    (IntegerPolyRootReplay.add (IntegerPolyRootReplay.mul recordedMinor inverse)
      (IntegerPolyRootReplay.mul monicComplement multiplierBlocks.flatten)) [1]).map (fun k=>k/1031)

private def carryBlocks : List ZP :=
  List.ofFn (fun i : Fin 9=>(signedCarry.drop (6*i.val)).take 6)

private theorem checked :
    Chunked.check 1073741824 1031 minorBlocks inverseBlocks complementBlocks multiplierBlocks carryBlocks=true := by
  decide

private theorem recorded_bezout {R : Type*} [CommRing R] (x : R) :
    eval recordedMinor x*eval inverse x+eval monicComplement x*eval multiplierBlocks.flatten x=
      ((1031:ℤ):R)*eval carryBlocks.flatten x+1 :=
  Chunked.correct x checked

theorem inverse_at_complement_root {R : Type*} [CommRing R] (x : R)
    (primeZero : ((1031:ℤ):R)=0) (root : eval monicComplement x=0) :
    eval recordedMinor x*eval inverse x=1 := by
  have h:=recorded_bezout x
  rw [root,zero_mul,add_zero,primeZero,zero_mul,zero_add] at h
  exact h

theorem recorded_minor_unit {R : Type*} [CommRing R] (x : R)
    (primeZero : ((1031:ℤ):R)=0) (root : eval monicComplement x=0) :
    IsUnit (eval recordedMinor x) :=
  isUnit_iff_exists_inv.mpr ⟨_,inverse_at_complement_root x primeZero root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Record
