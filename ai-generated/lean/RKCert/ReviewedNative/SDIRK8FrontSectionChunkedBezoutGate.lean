module

public import RKCert.ReviewedNative.SDIRK8FrontSectionBezoutData
public import RKCert.ReviewedNative.IntegerChunkedBezout

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

def packedBase : ℕ := 1128430269653696552505663664688505519051893948117725342710709407999638941941219040912833546632301522012495604549678634617312701794930960696933850145274509219899605219518447018369658381698338332600334225533767288503097470829739413943739519714331064178097205003926859545229038622328927117691927971265095131106901145206539640038505022502031780376472027866138952425537536
def clockSBlocks : List ZP := [clockS0]
def clockNBlocks : List ZP := [clockN0,clockN1,clockN2,clockN3,clockN4,clockN5,clockN6,clockN7,clockN8]
def bezABlocks : List ZP := [bezA0,bezA1,bezA2,bezA3,bezA4,bezA5,bezA6,bezA7,bezA8]
def bezBBlocks : List ZP := [bezB0]
def carryBlocks : List ZP := [carry0,carry1,carry2,carry3,carry4,carry5,carry6,carry7,carry8,carry9]

set_option maxRecDepth 2048 in
theorem bezout_check : Chunked.check packedBase 1009 bezABlocks clockSBlocks bezBBlocks clockNBlocks carryBlocks=true := by decide

theorem bezout_value {R : Type*} [CommRing R] (x : R) :
    eval bezABlocks.flatten x*eval clockSBlocks.flatten x+eval bezBBlocks.flatten x*eval clockNBlocks.flatten x=1009*eval carryBlocks.flatten x+1 := by
  simpa only [Int.cast_ofNat] using Chunked.correct x bezout_check

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
