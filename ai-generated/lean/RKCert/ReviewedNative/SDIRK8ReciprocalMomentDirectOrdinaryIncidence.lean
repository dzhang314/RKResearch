module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentDirectOrdinaryFlow
public import RKCert.ReviewedNative.SDIRK8CleanOpeningForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Direct physical incidence from the first three taps only. The
rotated signed-column relation and the early forward follower pay
the whole three-row determinant, without any fifth-tap certificate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open GradedPathHeight ShiftedWords CubicReads DelayedRatio

variable {K : Type*} [Field K] [CharZero K]

theorem ordinary_forward_read (u a : K) (clean : beta u=0) :
    ordinaryForwardPoly u a=12*integratedStrictMark (forwardCoefficients u) a ∧
    (2+4*u)=12*forwardEpsilon u := by
  have Q : u^2=1+2*u := by
    unfold beta at clean
    linear_combination -clean
  have live : u≠0 := by
    intro hz
    rw [hz] at Q
    norm_num at Q
  have den : (2:K)*u^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 live)
  have quotient (n c : K) (e : n=c*u^2) : 2*(n/(2*u^2))=c := by
    rw [←mul_div_assoc]
    apply (div_eq_iff den).mpr
    rw [e]
    ring
  have e0 : (1+u)*(1+2*u)=(1+u)*u^2:=by rw [Q]
  have e1 : -2-3*u=(u-4)*u^2:=by linear_combination -(u-2)*Q
  have e2 : 1=(5-2*u)*u^2:=by linear_combination (2*u-1)*Q
  have c0 : 2*forwardCoefficients u 0=1+u:=quotient _ _ e0
  have c1 : 2*forwardCoefficients u 1=u-4:=quotient _ _ e1
  have c2 : 2*forwardCoefficients u 2=5-2*u:=quotient _ _ e2
  constructor
  · unfold ordinaryForwardPoly integratedStrictMark
    linear_combination (6-6*a)*c0+(6*a-3*a^2)*c1+(6*a^2-2*a^3)*c2
  · unfold forwardEpsilon
    linear_combination 2*c2

theorem ordinary_rear_brackets (v y E O : K) (live : beta v≠0) :
    momentBE v 1 y E O=6*beta v*(feed v*O-signedCorrection v y*E) ∧
    momentZE v 1 y E O=6*beta v*(quadraticMark (signedCoefficients v) y*O-
      integratedStrictMark (signedCoefficients v) y*E) := by
  let t:=signedCoefficients v
  let k:=feed v
  let B:=beta v
  have d : momentRearD v 1 y=6*B*signedCorrection v y := by
    change (-6*k-3*B*t 1-2*t 2*(B-1))*1+(6*k-2*t 2*(B+1))*y=
      6*B*(k*((y-1)/B)-t 1/2-t 2*(1+y+(y-1)/B)/3)
    field_simp [show B≠0 from live]
    ring
  have p : momentRearP v 1 y=6*B*integratedStrictMark t y := by
    change (-6*B*t 0)*1^3+(6*B*(t 0-t 1))*1^2*y+
      (3*B*t 1-6*B*t 2)*1*y^2+2*B*t 2*y^3=
      6*B*(-(t 0)+(t 0-t 1)*y+(t 1/2-t 2)*y^2+(t 2/3)*y^3)
    ring
  have tval : momentRearT v 1 y=quadraticMark t y := by
    change t 0*1^2+t 1*1*y+t 2*y^2=t 0+t 1*y+t 2*y^2
    ring
  constructor
  · unfold momentBE
    rw [d]
    change 6*B*k*1*O-(6*B*signedCorrection v y)*E=6*B*(k*O-signedCorrection v y*E)
    ring
  · unfold momentZE
    rw [p,tval]
    change 6*B*1*quadraticMark t y*O-(6*B*integratedStrictMark t y)*E=
      6*B*(quadraticMark t y*O-integratedStrictMark t y*E)
    ring

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_ordinary_forward_tap (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0) (i : Fin 3) :
    let p:=momentStageDeck F 6 (by decide) (ordinarySite i)
    integratedStrictMark (forwardCoefficients (F.t/g)) (ordinaryClock A g p)=
      forwardEpsilon (F.t/g)*sourceColumn F p := by
  let u:=F.t/g
  let a:=forwardCoefficients u
  let j : Fin 10:=⟨i.val+1,by have t:=i.isLt;omega⟩
  let p:=F.spine.node j
  have ends:=F.ends o lo ng hd
  have hu : u≠0:=div_ne_zero ends.live_front ng
  have k : feed u=4*u:=by unfold feed;rw [clean,zero_mul,sub_zero]
  have klive : feed u≠0:=k.trans_ne (mul_ne_zero (by norm_num) hu)
  have ne : p≠F.spine.node 0:=by
    intro same
    have h:=congrArg Fin.val (F.spine.node.injective same)
    change i.val+1=0 at h
    omega
  have low : j.val<4:=by have h:=i.isLt;change i.val+1<4;omega
  obtain ⟨_E,O⟩:=forward_two_reads F o lo ng hd clean sourceOnly
  have gone:=forward_follower_early F ng ends low
  have e:=(O p ne).symm.trans gone
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left klive)

theorem actual_direct_ordinary_deck_minor (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (x : K) (d : Fin 6→K) (hx : x*g=1)
    (actual : ∀j,d j=x*physicalSixClocks F j) :
    ordinaryDeckMinor x (F.t/g) (F.u/g) d=0 := by
  let c:=physicalSixClocks F
  let e:=fun j=>x*c j
  let u:=F.t/g
  let v:=F.u/g
  have eq : d=e:=funext actual
  rw [eq]
  obtain ⟨l,m,inc⟩:=actual_incidence F o lo ng hd sourceOnly opposite
  have xeq : x=(1:K)/g:=(eq_div_iff ng).mpr hx
  have bridge (i : Fin 3) :
      (ordinaryDeckRow x u v e i).u=l*(ordinaryDeckRow x u v e i).v+
        m*(ordinaryDeckRow x u v e i).w := by
    let p:=momentStageDeck F 6 (by decide) (ordinarySite i)
    let a:=e (ordinarySite i)
    let y:=oppositeClock A g p
    let E:=oppositeAccelerator F p
    let O:=oppositeFollower F p
    let σ:=(40320:K)*x^5*clockProduct (c 5::ordinaryInterior c i) (nodes A p)
    have aClock : a=ordinaryClock A g p:=by
      change x*nodes A p=nodes A p/g
      rw [xeq]
      ring
    have yClock : x-a=y:=by
      change x-x*nodes A p=(1-nodes A p)/g
      rw [xeq]
      ring
    obtain ⟨P,eps⟩:=ordinary_forward_read u a clean
    have tap : ordinaryForwardPoly u a=(2+4*u)*sourceColumn F p:=by
      rw [P,aClock,actual_ordinary_forward_tap F o lo ng hd clean sourceOnly i,eps]
      ring
    obtain ⟨Eeq,Oeq⟩:=actual_ordinary_divided_scale F o lo ng hd sourceOnly i x hx
    change ordinaryDividedE x v (e 5) (ordinaryInterior e i)=σ*E at Eeq
    change ordinaryDividedO x v a (e 5) (ordinaryInterior e i)=σ*O at Oeq
    obtain ⟨B,Z⟩:=ordinary_rear_brackets v y (σ*E) (σ*O) opposite
    let E' := ordinaryDividedE x v (e 5) (ordinaryInterior e i)
    let O' := ordinaryDividedO x v a (e 5) (ordinaryInterior e i)
    change ordinaryForwardPoly u a*momentBE v 1 (x-a) E' O'=
      l*((2+4*u)*momentZE v 1 (x-a) E' O')+
      m*((2+4*u)*(x-a)*momentZE v 1 (x-a) E' O')
    change E'=σ*E at Eeq
    change O'=σ*O at Oeq
    rw [Eeq,Oeq,yClock,tap,B,Z]
    have physical : sourceColumn F p*(feed v*O-signedCorrection v y*E)=
        (l+m*y)*(quadraticMark (signedCoefficients v) y*O-
          integratedStrictMark (signedCoefficients v) y*E):=inc p
    linear_combination ((2+4*u)*(6*beta v)*σ)*physical
  change ordinaryDeckMinor x u v e=0
  unfold ordinaryDeckMinor det3
  rw [bridge 0,bridge 1,bridge 2]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
