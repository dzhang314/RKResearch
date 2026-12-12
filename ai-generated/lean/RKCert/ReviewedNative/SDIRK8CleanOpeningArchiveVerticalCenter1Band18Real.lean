module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1PackedBands
import RKCert.ReviewedNative.IntegerChunkedBezout
import RKCert.ReviewedNative.IntegerPackedQuotientDecode
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact signed read and norm bound for real q18 only. The single
quadratic basis weight and both integer relations are kernel-checked.
No other band, imaginary read, or completed factor is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock
open VerticalCenter2Cross (baseOpening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def centerOneBandRadix : ℕ := 26959946667150639794667015087019630673637144422540572481103610249216
def centerOneBand18RealData : ℤ×ℕ := (27032115363614605490313411650133836827129480346548809259367068279625803643927119118454890701359271560738260375740834006421616012864164199378737310632394110929178141426992119923047723344511779068088597882753356911017181137446354388298669946617524170165427683966951200545080361409085398107732270337593850969580143411533220650973016839854383819274631139077454309821784756876106735662243017581629891342870955461997601851916611300750307463885126640656787347545355322810844685759278480379238226500421788098663723088614366383177565643496182171594431335270175849771792309364653622473737010224750269658398613360469382068747716463228792240756609997951655641755488351500468418868428631270917829095613255660091340295015790672623480301341055082072035354812369442427461627527143573916889390751552798787208124141075572011143279782466108294618145720151253688273270101141710483895366361288240933218907360490856493812339569421043705375224849701275801091813934788257752316429531018620129685159739469471398696181918353649884962757113529758879387101306169058920431305857803036239857279531196253407572933852793491531405970246210345206559895421464219353511271142500391100362536647307085131148626036274971348623332671242407051689616819084503023773730796972320888170179667259071805228067544828636782909586631207138724477869129410245063507728337311303344909719374720072928021388222986087904070946356963768851098623416927332110780328497616657128451780788180598827441385621374117262212611606648090876777756139915609673018048667239092725379761428026810281780194243903600599500182717738439308469828375020817924085416757598519409454381569678803624567388730826672933866175849721147698562184868999671368569701583398387322359220297080323418663145725067589669544560099538206169157672261646876997931441608474967094134479046631308523662248527974663065127944916863828515498271427359808064027953387009289616017163261688588345505300113293160812260194294282540010623224698793502557098229109476655579685593439889303685280516648342435534448077036196920194950618113331577792454001927467542244656850369028352923151716798997515424714057371586214099168039200118500466937912883757959959387262109756572009032997693698543091943153063255295021486348651406734124932704355348889803016101366653867254772226103674224177583509735308800518654873634052503453435285536420776710167632954978705851259560219077337623635941710002846597123861551012627548269915834228877159007135606593532308161012811047691554557445765392558011196698852134490378352578788515339479296437527819231593903861096268431839441432565510746023904038128121472690744392941969037579399146027518645277606391283718966293653491654946811234990089964352886072821193077280676187030524800157984918153211957759866775281650243619414317144130502696577903923902882495243197850617446951984423627378906598429682378152014175598769624977874972794647347592813457606559168290750764096,105312291668557186697918027683670432318895095400549111254310977536)

private theorem band18_weight :
    (7:Base)*baseOpening^18=(⟨27166293,19209470⟩:Base) := by decide

/-- Scale once after a common polynomial read, or scale each short
block before the same shift. This uses only the append identity. -/
private def weightedRead (x w : ℤ) : List ZP→ℤ
  | []=>0
  | p::ps=>w*eval p x+x^p.length*weightedRead x w ps

private theorem weighted_flatten (x w : ℤ) (ps : List ZP) :
    w*eval ps.flatten x=weightedRead x w ps := by
  induction ps with
  | nil=>
    change w*0=0
    exact mul_zero w
  | cons p ps ih=>
    rw [List.flatten_cons,Chunked.eval_append,weightedRead,←ih]
    ring

private def q18Polynomial : ZP := SymmetricSource.q18.head!
private theorem q18_singleton : SymmetricSource.q18=[q18Polynomial] := rfl

private def p0 : ZP := q18Polynomial.take 8
private def p1 : ZP := (q18Polynomial.drop 8).take 8
private def p2 : ZP := (q18Polynomial.drop 16).take 8
private def p3 : ZP := (q18Polynomial.drop 24).take 8
private def p4 : ZP := (q18Polynomial.drop 32).take 8
private def p5 : ZP := q18Polynomial.drop 40

private theorem q18_split : q18Polynomial=([p0,p1,p2,p3,p4,p5] : List ZP).flatten := rfl
private theorem p0_length : p0.length=8 := rfl
private theorem p1_length : p1.length=8 := rfl
private theorem p2_length : p2.length=8 := rfl
private theorem p3_length : p3.length=8 := rfl
private theorem p4_length : p4.length=8 := rfl

private abbrev radixEight : ℤ := (centerOneBandRadix:ℤ)^8

-- The existing packed integer occurs once. No extra coefficient
-- array or packed literal is shipped for the six short checks.
private def bandDigit (i : ℕ) : ℤ :=
  (signedDigits (centerOneBandRadix^8) 6 centerOneBand18RealData.1)[i]!

private theorem read0 : (27166293:ℤ)*eval p0 (centerOneBandRadix:ℤ)=bandDigit 0 := by decide
private theorem read1 : (27166293:ℤ)*eval p1 (centerOneBandRadix:ℤ)=bandDigit 1 := by decide
private theorem read2 : (27166293:ℤ)*eval p2 (centerOneBandRadix:ℤ)=bandDigit 2 := by decide
private theorem read3 : (27166293:ℤ)*eval p3 (centerOneBandRadix:ℤ)=bandDigit 3 := by decide
private theorem read4 : (27166293:ℤ)*eval p4 (centerOneBandRadix:ℤ)=bandDigit 4 := by decide
private theorem read5 : (27166293:ℤ)*eval p5 (centerOneBandRadix:ℤ)=bandDigit 5 := by decide

-- This is only a six-integer balanced-radix recombination, not a
-- seventh read of any polynomial block.
private theorem recombine :
    bandDigit 0+radixEight*(bandDigit 1+radixEight*(bandDigit 2+radixEight*
      (bandDigit 3+radixEight*(bandDigit 4+radixEight*bandDigit 5))))=
      centerOneBand18RealData.1 := by
  decide

private theorem band18_real_value :
    Packing.read (centerOneBandRadix:ℤ) (centerOneBand Zsqrtd.re 18 [SymmetricSource.q18])=
      centerOneBand18RealData.1 := by
  calc
    _=(27166293:ℤ)*eval q18Polynomial (centerOneBandRadix:ℤ) := by
      rw [centerOneBand,band18_weight,q18_singleton]
      change (27166293:ℤ)*eval q18Polynomial (centerOneBandRadix:ℤ)+0+0=_
      simp only [add_zero]
    _=weightedRead (centerOneBandRadix:ℤ) 27166293 [p0,p1,p2,p3,p4,p5] :=
      (congrArg (fun q : ZP=>(27166293:ℤ)*eval q (centerOneBandRadix:ℤ)) q18_split).trans
        (weighted_flatten (centerOneBandRadix:ℤ) 27166293 [p0,p1,p2,p3,p4,p5])
    _=_ := by
      simpa only [weightedRead,p0_length,p1_length,p2_length,p3_length,p4_length,
        mul_zero,add_zero,read0,read1,read2,read3,read4,read5,radixEight] using recombine

private theorem band18_real_bound :
    bound (centerOneBand Zsqrtd.re 18 [SymmetricSource.q18])≤centerOneBand18RealData.2 := by
  rw [centerOneBand,band18_weight]
  decide

theorem center_one_band18_real_fit :
    BandsFit centerOneBandRadix Zsqrtd.re 18 [[SymmetricSource.q18]] [centerOneBand18RealData] :=
  ⟨band18_real_value,band18_real_bound,trivial⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
