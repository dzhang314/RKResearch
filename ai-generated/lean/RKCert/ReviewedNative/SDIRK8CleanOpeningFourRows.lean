module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningFifth
public import RKCert.ReviewedNative.SDIRK8CleanOpeningForward
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The four original incidence rows use the first four nonsource
sites. The fifth-stage numerator may vanish; no inverse of it or of a
nodal difference occurs in these conditions. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open GradedPathHeight ShiftedWords CubicReads DelayedRatio
open scoped Matrix

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def firstFourSite (j : Fin 4) : Fin 10 := ⟨j.val+1,by omega⟩

def ordinaryTapMultiplier (F : Frame A b g) (j : Fin 4) :=
  let u:=F.t/g
  if j=3 then fifthNumerator F*forwardEpsilon u else forwardEpsilon u

def ordinaryTapNumerator (F : Frame A b g) (j : Fin 4) :=
  let a:=forwardCoefficients (F.t/g)
  let x:=ordinaryClock A g (F.spine.node (firstFourSite j))
  let p:=integratedStrictMark a x
  if j=3 then fifthNumerator F*p-
    fifthDenominator F*(x-ordinaryClock A g (F.spine.node 3))*quadraticMark a x
  else p

theorem normalized_fifth_uncancelled (F : Frame A b g) (o : HasOrder 8 A b) (ng : g≠0)
    (h : F.Ends) :
    fifthDenominator F*((ordinaryClock A g (F.spine.node 4)-ordinaryClock A g (F.spine.node 3))*
      forwardAccelerator F (F.spine.node 4))=
    fifthNumerator F*forwardFollower F (F.spine.node 4) := by
  have r:=fifth_uncancelled F o h
  rw [actual_forward_accelerator F ng,actual_forward_follower F ng]
  let x:=nodes A (F.spine.node 4)
  let a:=nodes A (F.spine.node 3)
  let j:=F.spine.node 4
  change fifthDenominator F*((x/g-a/g)*((2/g^5)*F.frontHead j))=
    fifthNumerator F*((2/g^6)*FrontRead.hop A g F.frontHead j)
  have scale : (x/g-a/g)*((2/g^5)*F.frontHead j)=(2/g^6)*((x-a)*F.frontHead j) := by
    field_simp [ng]
  rw [scale]
  linear_combination (2/g^6)*r

theorem four_forward_tap_reads (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (j : Fin 4) :
    ordinaryTapNumerator F j=ordinaryTapMultiplier F j*
      sourceColumn F (F.spine.node (firstFourSite j)) := by
  let u:=F.t/g
  let a:=forwardCoefficients u
  let i:=F.spine.node (firstFourSite j)
  have h:=F.ends o lo ng hd
  have hu : u≠0:=div_ne_zero h.live_front ng
  have k : feed u=4*u:=by unfold feed;rw [clean,zero_mul,sub_zero]
  have klive : feed u≠0:=k.trans_ne (mul_ne_zero (by norm_num) hu)
  have ne : i≠F.spine.node 0:=by
    intro same
    have hh:=congrArg Fin.val (F.spine.node.injective same)
    change j.val+1=0 at hh
    omega
  obtain ⟨E,O⟩:=forward_two_reads F o lo ng hd clean sourceOnly
  by_cases hj : j=3
  · subst j
    have ne4 : F.spine.node 4≠F.spine.node 0:=ne
    have zero : (Pi.single (F.spine.node 0) (1:K) : Fin s→K) (F.spine.node 4)=0:=by
      rw [Pi.single_eq_of_ne ne4]
    have ei:=E (F.spine.node 4)
    rw [zero,sub_zero] at ei
    have oi:=O (F.spine.node 4) ne4
    have r:=normalized_fifth_uncancelled F o ng h
    rw [ei,oi] at r
    have siteFour : firstFourSite (3:Fin 4)=4:=rfl
    simp only [ordinaryTapNumerator,ordinaryTapMultiplier,↓reduceIte,siteFour]
    apply mul_left_cancel₀ klive
    linear_combination -r
  · have lt : (firstFourSite j).val<4:=by
      have hval : j.val≠3:=fun e=>hj (Fin.ext e)
      change j.val+1<4
      omega
    have gone:=forward_follower_early F ng h lt
    have e:=(O i ne).symm.trans gone
    simp only [ordinaryTapNumerator,ordinaryTapMultiplier,hj,↓reduceIte]
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left klive)

def signedLeft (F : Frame A b g) (i : Fin s) :=
  let v:=F.u/g
  feed v*oppositeFollower F i-signedCorrection v (oppositeClock A g i)*oppositeAccelerator F i

def signedRight (F : Frame A b g) (i : Fin s) :=
  let v:=F.u/g
  let a:=signedCoefficients v
  let y:=oppositeClock A g i
  quadraticMark a y*oppositeFollower F i-integratedStrictMark a y*oppositeAccelerator F i

def physicalIncidenceRow (F : Frame A b g) (j : Fin 4) : Fin 3→K :=
  let i:=F.spine.node (firstFourSite j)
  let left:=ordinaryTapNumerator F j*signedLeft F i
  let right:=ordinaryTapMultiplier F j*signedRight F i
  ![left,right,oppositeClock A g i*right]

def incidenceDet {R : Type*} [CommRing R] (M : Fin 3→Fin 3→R) :=
    M 0 0*(M 1 1*M 2 2-M 1 2*M 2 1)
   -M 0 1*(M 1 0*M 2 2-M 1 2*M 2 0)
   +M 0 2*(M 1 0*M 2 1-M 1 1*M 2 0)

theorem actual_four_incidence_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0) (scale : Fin 4→K) (pick : Fin 3→Fin 4) :
    incidenceDet (fun r c=>scale (pick r)*physicalIncidenceRow F (pick r) c)=0 := by
  obtain ⟨l,m,eq⟩:=actual_incidence F o lo ng hd sourceOnly opposite
  have bridge (j : Fin 4) : physicalIncidenceRow F j 0=
      l*physicalIncidenceRow F j 1+m*physicalIncidenceRow F j 2 := by
    let i:=F.spine.node (firstFourSite j)
    let s:=ordinaryTapMultiplier F j
    change ordinaryTapNumerator F j*signedLeft F i=l*(s*signedRight F i)+
      m*(oppositeClock A g i*(s*signedRight F i))
    have signed : sourceColumn F i*signedLeft F i =
        (l+m*oppositeClock A g i)*signedRight F i := eq i
    rw [four_forward_tap_reads F o lo ng hd clean sourceOnly j,mul_assoc,signed]
    ring
  simp only [incidenceDet,bridge]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
