module

public import RKCert.ReviewedNative.SDIRK8GuardedEarlyMatrix
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularT
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularH
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularBeta
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularSlope
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularFeed
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularAdj
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularDivisor
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularFh
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularM31
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularM32
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularM20
public import RKCert.ReviewedNative.SDIRK8GuardedTwoRegularM30
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
open IntegerPolyRootReplay ScalarFibreReduction ScalarFibreReduction.Guarded
open ScalarFibreReduction.Guarded.RegularRows
open DelayedRatio DelayedRatio.FourthTaps DelayedRatio.FifthTaps
open RegularMatrix
local notation "val" => IntegerPolyRootReplay.eval
open Graded.VerticalSexticProjection.Two
variable {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}

def earlyValues:=earlyResidue tRes adjRes m20Res m30Res m31Res m32Res

theorem early_matrix (B : Context 1009 diagonal f q) (t a : K) (ng : B.physical≠0)
    (pv : Presented f q (t/B.physical) (val oppositeValue B.residue))
    (pa : Presented f q a (val aResidue B.residue)) :
    ∀i j,Presented f q (early B.physical t a i j) (val (earlyValues i j) B.residue):=by
  let g:=B.physical
  let v:=t/g
  let h:=a-g
  let be:=DelayedRatio.beta v
  let sl:=DelayedRatio.slope v
  let fe:=DelayedRatio.feed v
  let adj:=openingAdj g t
  let dd:=FourthTaps.divisor g v t h adj
  let fh:=FourthTaps.forcing g v h
  let m31:=(fourthPair g t h).1
  let m32:=(fourthPair g t h).2
  let m20:=2*t-adj
  let m30:=h-m31-m32
  have pg:=B.indeterminate
  have pt : Presented f q t (val tRes B.residue):=by
    refine relabel (tValue B ![g,v] (B.cons pg (B.cons pv B.nil))) (Eq.trans ?_ (show (g*v)=t from (mul_comm g v).trans (div_mul_cancel₀ t ng)))
    simp [tN,Term.value]
  have ph : Presented f q h (val hRes B.residue):=by
    refine relabel (hValue B ![a,g] (B.cons pa (B.cons pg B.nil))) (Eq.trans ?_ (show (a-g)=h from rfl))
    simp [hN,Term.value]
  have pbeta : Presented f q be (val betaRes B.residue):=by
    refine relabel (betaValue B ![v] (B.cons pv B.nil)) (Eq.trans ?_ (show ((1+(2*v))-(v*v))=be from by simp only [be,DelayedRatio.beta,pow_two]))
    simp [betaN,Term.value]
  have pslope : Presented f q sl (val slopeRes B.residue):=by
    refine relabel (slopeValue B ![v] (B.cons pv B.nil)) (Eq.trans ?_ (show ((3*v)-2)=sl from rfl))
    simp [slopeN,Term.value]
  have pfeed : Presented f q fe (val feedRes B.residue):=by
    refine relabel (feedValue B ![v,be] (B.cons pv (B.cons pbeta B.nil))) (Eq.trans ?_ (show ((4*v)-(be*(2-v)))=fe from rfl))
    simp [feedN,Term.value]
  have padj : Presented f q adj (val adjRes B.residue):=by
    refine relabel (adjValue B ![sl,t,fe] (B.cons pslope (B.cons pt (B.cons pfeed B.nil)))) (Eq.trans ?_ (show (((2*t)*sl)/fe)=adj from rfl))
    simp [adjN,adjD,Term.value]
  have pdivisor : Presented f q dd (val divisorRes B.residue):=by
    refine relabel (divisorValue B ![h,t,adj,be,g] (B.cons ph (B.cons pt (B.cons padj (B.cons pbeta (B.cons pg B.nil)))))) (Eq.trans ?_ (show ((((2*t)-h)*((4*h)-((2*be)*(((2*g)-(2*t))+adj))))-((((8*t)-adj)-(2*h))*((2*h)-(be*((2*g)-t)))))=dd from rfl))
    simp [divisorN,Term.value]
  have pfh : Presented f q fh (val fhRes B.residue):=by
    refine relabel (fhValue B ![h,be,g] (B.cons ph (B.cons pbeta (B.cons pg B.nil)))) (Eq.trans ?_ (show (h*((((be*(g*g))-(g*g))-((2*g)*h))+(h*h)))=fh from by simp only [fh,forcing,be,pow_two]))
    simp [fhN,Term.value]
  have pm31 : Presented f q m31 (val m31Res B.residue):=by
    refine relabel (m31Value B ![fh,adj,h,t,dd] (B.cons pfh (B.cons padj (B.cons ph (B.cons pt (B.cons pdivisor B.nil)))))) (Eq.trans ?_ (show (((0-(((8*t)-adj)-(2*h)))*fh)/(t*dd))=m31 from by simp only [m31,fourthPair,secondMinor,zero_sub];rfl))
    simp [m31N,m31D,Term.value]
  have pm32 : Presented f q m32 (val m32Res B.residue):=by
    refine relabel (m32Value B ![fh,h,t,dd] (B.cons pfh (B.cons ph (B.cons pt (B.cons pdivisor B.nil))))) (Eq.trans ?_ (show ((((2*t)-h)*fh)/(t*dd))=m32 from rfl))
    simp [m32N,m32D,Term.value]
  have pm20 : Presented f q m20 (val m20Res B.residue):=by
    refine relabel (m20Value B ![adj,t] (B.cons padj (B.cons pt B.nil))) (Eq.trans ?_ (show ((2*t)-adj)=m20 from rfl))
    simp [m20N,Term.value]
  have pm30 : Presented f q m30 (val m30Res B.residue):=by
    refine relabel (m30Value B ![m32,h,m31] (B.cons pm32 (B.cons ph (B.cons pm31 B.nil)))) (Eq.trans ?_ (show ((h-m31)-m32)=m30 from rfl))
    simp [m30N,Term.value]
  have p0 : Presented f q (0:K) (val [] B.residue):=by
    simpa only [IntegerPolyRootReplay.eval,map_zero] using Presented.of_source f q (0:A)
  intro i
  fin_cases i
  · exact (B.cons p0 (B.cons p0 (B.cons p0 (B.cons p0 (B.cons p0 B.nil)))))
  · exact (B.cons pt (B.cons p0 (B.cons p0 (B.cons p0 (B.cons p0 B.nil)))))
  · exact (B.cons pm20 (B.cons padj (B.cons p0 (B.cons p0 (B.cons p0 B.nil)))))
  · exact (B.cons pm30 (B.cons pm31 (B.cons pm32 (B.cons p0 (B.cons p0 B.nil)))))

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreTwo.RegularRows
