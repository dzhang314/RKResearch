module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2UnscaledRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawGate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three exact exterior two-column wedges are the literal
fixed-center cubic times integer quadratic-basis polynomials.
Only their short signed coefficient witnesses are checked.
There is no inference of an actual cubic lift or jet. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Cross
open SmallProjectiveCubicCut NormalizedTable VerticalCenter2Model
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine IntegerPolyRootReplay.Packing

def cubicQData : QL := ([-157,840,-1200,840],[111,-588,720,0])

def wedgeQuotient : Fin 3→QL :=
  ![([0,-80923852800,3544464752640,-60935661158400,403000786944000,-929329525555200,536039600947200],[0,-48554311680,2330606960640,-41999479603200,282586093977600,-655483207680000,378723631104000]),
    ([0,-80923852800,3625388605440,-64965669027840,479231056281600,-1514894524416000,2126678851584000,-1072079201894400],[0,-48554311680,2379161272320,-44621412433920,334781979033600,-1065281598259200,1500328230912000,-757447262208000]),
    ([0,-242771558400,10633394257920,-185234699059200,1260469931212800,-3181278501273600,2144158403788800],[0,-145662935040,6991820881920,-127455068160000,882717386342400,-2243209199616000,1514894524416000])]

def firstCoord (i : Fin 3) : Fin 3 := ![0,0,1] i
def secondCoord (i : Fin 3) : Fin 3 := ![1,2,2] i

def mulReal (a b : QL) : Expr :=
  .plus (.times (.atom a.1) (.atom b.1)) (.coeff 2 (.times (.atom a.2) (.atom b.2)))

def mulImag (a b : QL) : Expr :=
  .plus (.times (.atom a.1) (.atom b.2)) (.times (.atom a.2) (.atom b.1))

def wheelReal (k : Fin 3) : Expr :=
  let i:=firstCoord k
  let j:=secondCoord k
  .minus (mulReal (sideData 0 i) (sideData 1 j)) (mulReal (sideData 0 j) (sideData 1 i))

def wheelImag (k : Fin 3) : Expr :=
  let i:=firstCoord k
  let j:=secondCoord k
  .minus (mulImag (sideData 0 i) (sideData 1 j)) (mulImag (sideData 0 j) (sideData 1 i))

private theorem realChecks (k : Fin 3) :
    equalCheck 590295810358705651712 (wheelReal k) (mulReal cubicQData (wedgeQuotient k))=true := by
  fin_cases k <;> decide

private theorem imagChecks (k : Fin 3) :
    equalCheck 590295810358705651712 (wheelImag k) (mulImag cubicQData (wedgeQuotient k))=true := by
  fin_cases k <;> decide

private theorem cross_coords {R : Type*} [CommRing R] (a b : Segre.Col R) (k : Fin 3) :
    cross a b k=columnEntry a (firstCoord k)*columnEntry b (secondCoord k)-
      columnEntry a (secondCoord k)*columnEntry b (firstCoord k) := by
  fin_cases k <;> rfl

private theorem read_mul_parts {R : Type*} [CommRing R] (f : Base→+*R) (x : R) (p q : QL) :
    Packing.read x (mulReal p q)+f (Zsqrtd.sqrtd:Base)*Packing.read x (mulImag p q)=
      semRead f x p*semRead f x q := by
  have t : f (Zsqrtd.sqrtd:Base)*f (Zsqrtd.sqrtd:Base)=(2:R) := by
    simpa only [map_mul,map_ofNat] using congrArg f
      (show (Zsqrtd.sqrtd:Base)*Zsqrtd.sqrtd=2 by decide)
  simp only [mulReal,mulImag,Packing.read,semRead,Int.cast_ofNat]
  rw [←t]
  ring

theorem cubic_Q_read {R : Type*} [CommRing R] (f : Base→+*R) (x : R) :
    semRead f x cubicQData=centerTwoCubic (f baseOpening) x := by
  simp [semRead,cubicQData,IntegerPolyRootReplay.eval,centerTwoCubic,baseOpening]
  ring

theorem actual_cross_factor {R : Type*} [CommRing R] (f : Base→+*R) (x : R) (k : Fin 3) :
    cross (sideColumn false x (f baseOpening)) (sideColumn true x (f baseOpening)) k=
      centerTwoCubic (f baseOpening) x*semRead f x (wedgeQuotient k) := by
  have a (j : Fin 3) : columnEntry (sideColumn false x (f baseOpening)) j=
      semRead f x (sideData 0 j) := actual_side_entry_read f x 0 j
  have b (j : Fin 3) : columnEntry (sideColumn true x (f baseOpening)) j=
      semRead f x (sideData 1 j) := actual_side_entry_read f x 1 j
  let i:=firstCoord k
  let j:=secondCoord k
  rw [cross_coords,a (firstCoord k),b (secondCoord k),a (secondCoord k),b (firstCoord k)]
  change semRead f x (sideData 0 i)*semRead f x (sideData 1 j)-
    semRead f x (sideData 0 j)*semRead f x (sideData 1 i)=_
  have r:=eq_of_packed x (realChecks k)
  have s:=eq_of_packed x (imagChecks k)
  calc
    _=Packing.read x (wheelReal k)+f (Zsqrtd.sqrtd:Base)*Packing.read x (wheelImag k) := by
      rw [←read_mul_parts f x,←read_mul_parts f x]
      simp only [wheelReal,wheelImag,Packing.read]
      ring
    _=_ := by
      rw [r,s,read_mul_parts,cubic_Q_read]

theorem exact_raw_R01_factor {R : Type*} [CommRing R] (f : Base→+*R) (x : R) :
    ∃ q0 q1 : R,archiveRawNormalizedR x (f baseOpening) (2:R) 0=
      centerTwoCubic (f baseOpening) x*q0 ∧
      archiveRawNormalizedR x (f baseOpening) (2:R) 1=centerTwoCubic (f baseOpening) x*q1 :=
  raw_R01_of_cross_factor x (f baseOpening) _ (fun k=>semRead f x (wedgeQuotient k))
    (actual_cross_factor f x)

noncomputable def cleanBase {R : Type*} [CommRing R] (u : R) (clean : u^2=1+2*u) : Base→+*R :=
  Zsqrtd.lift (d:=2) ⟨u-1,by
    rw [Int.cast_ofNat]
    linear_combination clean⟩

theorem clean_base_opening {R : Type*} [CommRing R] (u : R) (clean : u^2=1+2*u) :
    cleanBase u clean baseOpening=u := by
  change cleanBase u clean (1+Zsqrtd.sqrtd)=u
  rw [map_add,map_one]
  have e : cleanBase u clean (Zsqrtd.sqrtd:Base)=u-1 := by
    simp [cleanBase,Zsqrtd.lift_apply_apply]
  rw [e]
  ring

/-- Specializes U=1+√2 to the actual U using only its clean quadratic.
This says nothing about existence of an exact cubic root in a place. -/
theorem exact_clean_raw_R01_factor {R : Type*} [CommRing R] (u x : R)
    (clean : u^2=1+2*u) :
    ∃ q0 q1 : R,archiveRawNormalizedR x u (2:R) 0=centerTwoCubic u x*q0 ∧
      archiveRawNormalizedR x u (2:R) 1=centerTwoCubic u x*q1 := by
  have e:=exact_raw_R01_factor (cleanBase u clean) x
  rwa [clean_base_opening] at e

theorem exact_clean_raw_R01_zero_on_cubic {R : Type*} [CommRing R] (u x : R)
    (clean : u^2=1+2*u) (root : centerTwoCubic u x=0) :
    archiveRawNormalizedR x u (2:R) 0=0 ∧ archiveRawNormalizedR x u (2:R) 1=0 := by
  obtain ⟨a,b,h0,h1⟩:=exact_clean_raw_R01_factor u x clean
  rw [root,zero_mul] at h0 h1
  exact ⟨h0,h1⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Cross
