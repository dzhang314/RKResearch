module
public import RKCert.ReviewedNative.GradedPrimitives
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.CardinalPair

variable {R : Type*} [CommRing R]

def originalLobattoClockD (z : R) : R :=
  132*z^5-330*z^4+300*z^3-120*z^2+20*z-1

def monicScaledClockD (z : R) : R :=
  z^5-330*z^4+300*132*z^3-120*132^2*z^2+20*132^3*z-132^4

def cardinalQ3 (s : R) : R := s-330
def cardinalQ2 (s : R) : R := s*cardinalQ3 s+300*132
def cardinalQ1 (s : R) : R := s*cardinalQ2 s-120*132^2
def cardinalQ0 (s : R) : R := s*cardinalQ1 s+20*132^3

def reducedCardinalPair (s t : R) : R :=
  30*cardinalQ0 s+20*cardinalQ1 s*t+15*cardinalQ2 s*t^2+
    12*cardinalQ3 s*t^3+10*t^4

def clearedCardinalPair (s t : R) : R := 7*t^2*reducedCardinalPair s t

def bezoutTarget : ℕ := 39021578228176054377082956876939264

def cofactorU (s t : R) : R :=
  (-45321396569510)*s^4*t^4 + 13179953276989620*s^4*t^3 +
  (-972612281369581578)*s^4*t^2 + 21093274656619670340*s^4*t +
  (-134160231187262808000)*s^4 + 13677870646351725*s^3*t^4 +
  (-3704340493576796535)*s^3*t^3 + 251715584637470344050*s^3*t^2 +
  (-4868054151691818978000)*s^3*t + 28613128199769372758400*s^3 +
  (-627611710971110580)*s^2*t^4 + 156198245463854649000*s^2*t^3 +
  (-5782518901612505764800)*s^2*t^2 + (-93918802640787125971200)*s^2*t +
  1491133756926069504230400*s^2 + 8142727913073270000*s*t^4 +
  (-1907607305969062869600)*s*t^3 + (-67581490410791631077760)*s*t^2 +
  7961080049243999584473600*s*t + (-56003981895566615986859520)*s +
  191357270341000790400*t^4 + (-46581769541832187132800)*t^3 +
  5565711827213504705502720*t^2 + (-188097005154351815923991040)*t +
  1310320319126192695269273600

def cofactorV (s t : R) : R :=
  1359641897085300*s^3*t^4 + (-395398598309688600)*s^3*t^3 +
  29178368441087447340*s^3*t^2 + (-632798239698590110200)*s^3*t +
  4024806935617884240000*s^3 + 906427931390200*s^2*t^5 +
  (-673935184930344150)*s^2*t^4 + 130582460434695527610*s^2*t^3 +
  (-7973333032256503728300)*s^2*t^2 + 148724829174499825500000*s^2*t +
  (-858393845993081182752000)*s^2 + 679820948542650*s*t^6 +
  (-471256712081878800)*s*t^5 + 107504345421212971770*s*t^4 +
  (-10036658176514341406100)*s*t^3 + 272849053550020494624000*s*t^2 +
  2245301515228226323968000*s*t + (-44734012707782085126912000)*s +
  543856758834120*t^7 + (-363327499019151315)*t^6 +
  79788688999509138561*t^5 + (-7397099812110782284830)*t^4 +
  247509332260946439750000*t^3 + 3476623842142950860380800*t^2 +
  (-268655076615841377618816000)*t + 1680119456866998479605785600

def cofactorW (s t : R) : R :=
  453213965695100*s^4*t^3 + (-146373371846733900)*s^4*t^2 +
  (-2658101349764114100)*s^4*t + 129480093865949508000*s^4 +
  (-136778706463517250)*s^3*t^3 + 32065412444182278810*s^3*t^2 +
  1393018670141588635200*s^3*t + (-46753237911381221880000)*s^3 +
  6276117109711105800*s^2*t^3 + (-936779698925273887200)*s^2*t^2 +
  (-239118038730562525380000)*s^2*t + 5985805563084681699552000*s^2 +
  (-81427279130732700000)*s*t^3 + (-2863076599816888752000)*s*t^2 +
  8990037484127736886080000*s*t + (-225993325954654422160128000)*s +
  (-1913572703410007904000)*t^3 + 757226108574471909669120*t^2 +
  (-138429743362591416748151040)*t + 4147350632887618666960724736

/-- Explicit exact integer equation, prior to any field or
characteristic-zero hypothesis. No executable-evaluator axiom. -/
theorem cardinal_pair_exact_bezout (s t : R) :
    reducedCardinalPair s t * cofactorU s t+
      monicScaledClockD s * cofactorV s t +
      monicScaledClockD t * cofactorW s t=(bezoutTarget:R) := by
  simp only [reducedCardinalPair,cardinalQ0,cardinalQ1,cardinalQ2,cardinalQ3,
    monicScaledClockD,cofactorU,cofactorV,cofactorW,bezoutTarget]
  ring

/-- The two actual root equations and the nonzero cleared denominator
exclude zeros of the genuine primitive numerator on **all** ordered pairs,
diagonal and off-diagonal. The field only needs characteristic zero. -/
theorem cleared_cardinal_pair_nonzero {K : Type*} [Field K] [CharZero K] {s t : K}
    (hs : monicScaledClockD s=0) (ht : monicScaledClockD t=0) :
    clearedCardinalPair s t≠0 := by
  have clear : (bezoutTarget:K)≠0 := Nat.cast_ne_zero.mpr (by decide)
  have reduced : reducedCardinalPair s t≠0 := by
    intro zero
    have paid := cardinal_pair_exact_bezout s t
    simp only [hs,ht,zero,zero_mul,zero_add] at paid
    exact clear paid.symm
  have tn : t≠0 := by
    intro z
    subst t
    norm_num [monicScaledClockD] at ht
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 tn)) reduced

#print axioms cardinal_pair_exact_bezout
#print axioms cleared_cardinal_pair_nonzero

end RKResearch.Certified.Graded.ERK12.CardinalPair
end

