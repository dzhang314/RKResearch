module

public import RKCert.ReviewedNative.SDIRK8GuardedOneEarlyMatrix
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateY
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateDiff
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateR
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateCu
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateCv
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateHu
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateHv
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateDet
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateFy
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateRhsBase
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateRhs
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateU5
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateV5
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateHead
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateNext
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateM43
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateM42
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateM41
public import RKCert.ReviewedNative.SDIRK8GuardedOneLateM40

import Mathlib.Tactic.FinCases
@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing ScalarFibreReduction ScalarFibreReduction.Guarded
open DelayedRatio DelayedRatio.FourthTaps DelayedRatio.FifthTaps RegularMatrix
local notation "val" => IntegerPolyRootReplay.eval
open Graded.VerticalSexticProjection.One
variable {A K Q : Type*} [CommRing A] [Field K] [CommRing Q] {f : A→+*K} {q : A→+*Q}
def lastValues : Fin 5→ZP:=![m40Res,m41Res,m42Res,m43Res,[]]
def fullValues : Matrix (Fin 5) (Fin 5) ZP:=fun i=>Fin.lastCases lastValues RegularRows.earlyValues i

theorem full_low (k : Fin 4) (j : Fin 5) : fullValues k.castSucc j=RegularRows.earlyValues k j:=by
  fin_cases k <;> rfl

theorem full_matrix (B : Context 1009 diagonal f q) (t a x : K) (ng : B.physical≠0)
    (pv : Presented f q (t/B.physical) (val oppositeValue B.residue))
    (pa : Presented f q a (val aResidue B.residue)) (px : Presented f q x (val xResidue B.residue)) :
    ∀i j,Presented f q (Fifth.reconstructed dataOne B.physical t a x i j) (val (fullValues i j) B.residue):=by
  let g:=B.physical
  let v:=t/g
  let h:=a-g
  let be:=DelayedRatio.beta v
  let sl:=DelayedRatio.slope v
  let fe:=DelayedRatio.feed v
  let m31:=(fourthPair g t h).1
  let m32:=(fourthPair g t h).2
  let hop:=Bivariate.value g v (dataOne .hop true false false)
  let mark:=Bivariate.value g v (dataOne .hop true false true)
  let w:=Bivariate.value g v (dataOne .hop false false false)
  let y:=x-g
  let dx:=x-a
  let rr:=-(hop+a*mark)
  let cu:=cU g v y
  let cv:=cV v
  let hu:=hU v t y dx rr w
  let hv:=hV v rr
  let dt:=cu*hv-cv*hu
  let fy:=forcing g v y
  let rhsBase:=w*dx*sl
  let rhs:=w*dx*sl*(y-t)*y
  let u5:=(cramerPair g t y dx rr w).1
  let v5:=(cramerPair g t y dx rr w).2
  let head:=FifthTaps.headValue g t h (t*m31+2*t*m32)
  let nextHead:=headNext g t y u5 v5
  let m43:=nextHead/head
  let m42:=(v5-t*u5-h*(h-t)*m43)/(2*t^2)
  let m41:=(u5-2*t*m42-h*m43)/t
  let m40:=y-m41-m42-m43
  have pg:=B.indeterminate
  have phop:=h10Paired B v pv
  have pmark:=h10aPaired B v pv
  have pw:=h00Paired B v pv
  have earlyP:=RegularRows.early_matrix B t a ng pv pa
  have pt : Presented f q t (val RegularRows.tRes B.residue):=earlyP 1 0
  have pm31 : Presented f q m31 (val RegularRows.m31Res B.residue):=earlyP 3 1
  have pm32 : Presented f q m32 (val RegularRows.m32Res B.residue):=earlyP 3 2
  have ph : Presented f q h (val RegularRows.hRes B.residue):=by
    refine relabel (RegularRows.hValue B ![a,g] (B.cons pa (B.cons pg B.nil))) (Eq.trans ?_ (show (a-g)=h from rfl))
    simp [Guarded.RegularRows.hN,Term.value]
  have pbeta : Presented f q be (val RegularRows.betaRes B.residue):=by
    refine relabel (RegularRows.betaValue B ![v] (B.cons pv B.nil)) (Eq.trans ?_ (show ((1+(2*v))-(v*v))=be from by simp only [be,DelayedRatio.beta,pow_two]))
    simp [Guarded.RegularRows.betaN,Term.value]
  have pslope : Presented f q sl (val RegularRows.slopeRes B.residue):=by
    refine relabel (RegularRows.slopeValue B ![v] (B.cons pv B.nil)) (Eq.trans ?_ (show ((3*v)-2)=sl from rfl))
    simp [Guarded.RegularRows.slopeN,Term.value]
  have pfeed : Presented f q fe (val RegularRows.feedRes B.residue):=by
    refine relabel (RegularRows.feedValue B ![v,be] (B.cons pv (B.cons pbeta B.nil))) (Eq.trans ?_ (show ((4*v)-(be*(2-v)))=fe from rfl))
    simp [Guarded.RegularRows.feedN,Term.value]
  have py : Presented f q y (val yRes B.residue):=by
    refine relabel (yValue B ![x,g] (B.cons px (B.cons pg B.nil))) (Eq.trans ?_ (show (x-g)=y from rfl))
    simp [Guarded.LateRows.yN,Term.value]
  have pdiff : Presented f q dx (val diffRes B.residue):=by
    refine relabel (diffValue B ![x,a] (B.cons px (B.cons pa B.nil))) (Eq.trans ?_ (show (x-a)=dx from rfl))
    simp [Guarded.LateRows.diffN,Term.value]
  have pr : Presented f q rr (val rRes B.residue):=by
    refine relabel (rValue B ![hop,a,mark] (B.cons phop (B.cons pa (B.cons pmark B.nil)))) (Eq.trans ?_ (show (0-(hop+(a*mark)))=rr from by simp only [rr,zero_sub]))
    simp [Guarded.LateRows.rN,Term.value]
  have pcu : Presented f q cu (val cuRes B.residue):=by
    refine relabel (cuValue B ![y,be,g] (B.cons py (B.cons pbeta (B.cons pg B.nil)))) (Eq.trans ?_ (show (2*(((1+be)*y)-(be*g)))=cu from rfl))
    simp [Guarded.LateRows.cuN,Term.value]
  have pcv : Presented f q cv (val cvRes B.residue):=by
    refine relabel (cvValue B ![be] (B.cons pbeta B.nil)) (Eq.trans ?_ (show ((0-3)*be)=cv from by simp only [cv,cV,zero_sub,be]))
    simp [Guarded.LateRows.cvN,Term.value]
  have phu : Presented f q hu (val huRes B.residue):=by
    refine relabel (huValue B ![rr,dx,w,fe,y,sl,t] (B.cons pr (B.cons pdiff (B.cons pw (B.cons pfeed (B.cons py (B.cons pslope (B.cons pt B.nil)))))))) (Eq.trans ?_ (show ((rr*((fe*y)-(sl*t)))+((w*fe)*dx))=hu from rfl))
    simp [Guarded.LateRows.huN,Term.value]
  have phv : Presented f q hv (val hvRes B.residue):=by
    refine relabel (hvValue B ![rr,sl,fe] (B.cons pr (B.cons pslope (B.cons pfeed B.nil)))) (Eq.trans ?_ (show (rr*(sl-(2*fe)))=hv from rfl))
    simp [Guarded.LateRows.hvN,Term.value]
  have pdet : Presented f q dt (val detRes B.residue):=by
    refine relabel (detValue B ![cu,hv,cv,hu] (B.cons pcu (B.cons phv (B.cons pcv (B.cons phu B.nil))))) (Eq.trans ?_ (show ((cu*hv)-(cv*hu))=dt from rfl))
    simp [Guarded.LateRows.detN,Term.value]
  have pfy : Presented f q fy (val fyRes B.residue):=by
    refine relabel (fyValue B ![y,be,g] (B.cons py (B.cons pbeta (B.cons pg B.nil)))) (Eq.trans ?_ (show (y*((((be*(g*g))-(g*g))-((2*g)*y))+(y*y)))=fy from by simp only [fy,forcing,be,pow_two]))
    simp [Guarded.LateRows.fyN,Term.value]
  have prhsBase : Presented f q rhsBase (val rhsBaseRes B.residue):=by
    refine relabel (rhsBaseValue B ![sl,w,dx] (B.cons pslope (B.cons pw (B.cons pdiff B.nil)))) (Eq.trans ?_ (show ((w*dx)*sl)=rhsBase from rfl))
    simp [Guarded.LateRows.rhsBaseN,Term.value]
  have prhs : Presented f q rhs (val rhsRes B.residue):=by
    refine relabel (rhsValue B ![y,rhsBase,t] (B.cons py (B.cons prhsBase (B.cons pt B.nil)))) (Eq.trans ?_ (show ((rhsBase*(y-t))*y)=rhs from rfl))
    simp [Guarded.LateRows.rhsN,Term.value]
  have pu5 : Presented f q u5 (val u5Res B.residue):=by
    refine relabel (u5Value B ![fy,hv,cv,rhs,dt] (B.cons pfy (B.cons phv (B.cons pcv (B.cons prhs (B.cons pdet B.nil)))))) (Eq.trans ?_ (show (((fy*hv)-(cv*rhs))/dt)=u5 from rfl))
    simp [Guarded.LateRows.u5N,Guarded.LateRows.u5D,Term.value]
  have pv5 : Presented f q v5 (val v5Res B.residue):=by
    refine relabel (v5Value B ![cu,rhs,hu,fy,dt] (B.cons pcu (B.cons prhs (B.cons phu (B.cons pfy (B.cons pdet B.nil)))))) (Eq.trans ?_ (show (((cu*rhs)-(hu*fy))/dt)=v5 from rfl))
    simp [Guarded.LateRows.v5N,Guarded.LateRows.v5D,Term.value]
  have phead : Presented f q head (val headRes B.residue):=by
    refine relabel (headValue B ![g,h,fe,sl,t,m31,m32] (B.cons pg (B.cons ph (B.cons pfeed (B.cons pslope (B.cons pt (B.cons pm31 (B.cons pm32 B.nil)))))))) (Eq.trans ?_ (show (((g*g)*g)*(((sl*(h-t))*h)-(fe*((t*m31)+((2*t)*m32)))))=head from by simp only [head,FifthTaps.headValue,sl,fe,v,pow_succ,pow_zero,one_mul]))
    simp [Guarded.LateRows.headN,Term.value]
  have pnext : Presented f q nextHead (val nextRes B.residue):=by
    refine relabel (nextValue B ![g,sl,fe,v5,t,u5,y] (B.cons pg (B.cons pslope (B.cons pfeed (B.cons pv5 (B.cons pt (B.cons pu5 (B.cons py B.nil)))))))) (Eq.trans ?_ (show (((g*g)*g)*((sl*(v5-(t*u5)))-(fe*((2*v5)-(y*u5)))))=nextHead from by simp only [nextHead,headNext,sl,fe,v,pow_succ,pow_zero,one_mul]))
    simp [Guarded.LateRows.nextN,Term.value]
  have pm43 : Presented f q m43 (val m43Res B.residue):=by
    refine relabel (m43Value B ![nextHead,head] (B.cons pnext (B.cons phead B.nil))) (Eq.trans ?_ (show (nextHead/head)=m43 from rfl))
    simp [Guarded.LateRows.m43N,Guarded.LateRows.m43D,Term.value]
  have pm42 : Presented f q m42 (val m42Res B.residue):=by
    refine relabel (m42Value B ![v5,m43,t,u5,h] (B.cons pv5 (B.cons pm43 (B.cons pt (B.cons pu5 (B.cons ph B.nil)))))) (Eq.trans ?_ (show (((v5-(t*u5))-((h*(h-t))*m43))/(2*(t*t)))=m42 from by simp only [m42,pow_two]))
    simp [Guarded.LateRows.m42N,Guarded.LateRows.m42D,Term.value]
  have pm41 : Presented f q m41 (val m41Res B.residue):=by
    refine relabel (m41Value B ![u5,h,m43,m42,t] (B.cons pu5 (B.cons ph (B.cons pm43 (B.cons pm42 (B.cons pt B.nil)))))) (Eq.trans ?_ (show (((u5-((2*t)*m42))-(h*m43))/t)=m41 from rfl))
    simp [Guarded.LateRows.m41N,Guarded.LateRows.m41D,Term.value]
  have pm40 : Presented f q m40 (val m40Res B.residue):=by
    refine relabel (m40Value B ![m43,m42,y,m41] (B.cons pm43 (B.cons pm42 (B.cons py (B.cons pm41 B.nil))))) (Eq.trans ?_ (show (((y-m41)-m42)-m43)=m40 from rfl))
    simp [Guarded.LateRows.m40N,Term.value]
  have p0 : Presented f q (0:K) (val [] B.residue):=by
    simpa only [IntegerPolyRootReplay.eval,map_zero] using Presented.of_source f q (0:A)
  have w₀ : modelTable dataOne g v 0 .hop false false=w:=by simp [modelTable,w]
  have last : ∀j,Presented f q ((![m40,m41,m42,m43,0] : Fin 5→K) j) (val (lastValues j) B.residue):=
    B.cons pm40 (B.cons pm41 (B.cons pm42 (B.cons pm43 (B.cons p0 B.nil))))
  intro i
  refine Fin.lastCases ?_ (fun k=>?_) i
  · change ∀j,Presented f q (Fifth.reconstructed dataOne g t a x 4 j) (val (lastValues j) B.residue)
    unfold Fifth.reconstructed
    rw [w₀]
    exact last
  · intro j
    have eq:=congrFun (congrFun (early_eq dataOne g t a x) k) j
    change Fifth.reconstructed dataOne g t a x k.castSucc j=early g t a k j at eq
    rw [eq,full_low]
    exact earlyP k j

end RKResearch.Certified.Graded.DepthNine.Hybrid.PaidSextic.FibreOne.LateRows
