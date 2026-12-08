module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveDividedRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawGuardTransfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual four-row necessity after removing the extra factor
from the E read and the two visible rear beta column factors.
The omitted site's homogeneous pair may be zero. Replacing that
one pair by its actual affine pair proves the E equality without
ever cancelling any clock coordinate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut IntegralWord RegularClock ShiftedWords CubicReads DelayedRatio

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

omit [CharZero K] in
private theorem replace_omitted_site (F : Frame A b g) (p : Fin 6→Pair K)
    (q : Pair K) (i : Fin 4) :
    archivedSixMarks F (fun j=>if j=archiveOpeningIndex i then q else p j) i=
      archivedSixMarks F p i := by
  fin_cases i <;> rfl

omit [CharZero K] in
private theorem six_mark_word (F : Frame A b g) (p : Fin 6→Pair K) (i : Fin 4) :
    (archivedSixMarks F p i).map (fun r=>some r.2)=
      some (p 5)::archivePairWord p i := by
  simp only [archivedSixMarks,List.map_cons,archive_parameter_interior_word]

def archiveDividedNodalScale (F : Frame A b g) (p : Fin 6→Pair K) (i : Fin 4) : K :=
  (40320:K)*((archivedSixMarks F p i).map fun r=>r.2.z).prod

/-- The scale omits exactly the site whose E-word is read. Its
proof is valid for arbitrary fitted pairs, including (0,0). -/
theorem actual_divided_archive_nodal (F : Frame A b g) (ng : g≠0)
    (p : Fin 6→Pair K) (i : Fin 4)
    (valid : ∀j,(p j).x=(p j).z*nodes A (stageDeck F 6 (by decide) j)) :
    let v:=F.u/g
    let q:=g*(p (archiveOpeningIndex i)).z
    let σ:=archiveDividedNodalScale F p i
    g^4*archiveDividedE g v p i=σ*scalarAcceleratorRead F i ∧
      g^4*archiveParameterO g v p i=q*σ*scalarFollowerRead F i := by
  let d:=archiveOpeningIndex i
  let c : Pair K:=⟨nodes A (stageDeck F 6 (by decide) d),1⟩
  let p' : Fin 6→Pair K:=fun j=>if j=d then c else p j
  let v:=F.u/g
  have self : p' d=c:=by simp [p']
  have valid' : ∀j,(p' j).x=(p' j).z*nodes A (stageDeck F 6 (by decide) j) := by
    intro j
    by_cases eq : j=d
    · subst j
      rw [self]
      change c.x=1*nodes A (stageDeck F 6 (by decide) d)
      simp only [c,one_mul]
    · have ne : p' j=p j:=by simp [p',eq]
      rw [ne]
      exact valid j
  have same : archivedSixMarks F p' i=archivedSixMarks F p i :=
    replace_omitted_site F p c i
  have e:=(archived_nodal_common_scale F ng p' i valid').1
  change g^3*(g*(p' d).z*signedArchiveFlow g v
      ((archivedSixMarks F p' i).map fun r=>some r.2) 0)=
    ((40320:K)*(p' d).z*((archivedSixMarks F p' i).map fun r=>r.2.z).prod)*
      scalarAcceleratorRead F i at e
  rw [self,same,six_mark_word] at e
  change g^3*(g*1*archiveDividedE g v p i)=
    ((40320:K)*1*((archivedSixMarks F p i).map fun r=>r.2.z).prod)*
      scalarAcceleratorRead F i at e
  have f:=(archived_nodal_common_scale F ng p i valid).2
  rw [archive_parameter_nodal_O F p i] at f
  change g^3*archiveParameterO g v p i=
    ((40320:K)*(p d).z*((archivedSixMarks F p i).map fun r=>r.2.z).prod)*
      scalarFollowerRead F i at f
  constructor
  · change g^4*archiveDividedE g v p i=
      ((40320:K)*((archivedSixMarks F p i).map fun r=>r.2.z).prod)*scalarAcceleratorRead F i
    linear_combination e
  · change g^4*archiveParameterO g v p i=
      (g*(p d).z)*((40320:K)*((archivedSixMarks F p i).map fun r=>r.2.z).prod)*
        scalarFollowerRead F i
    linear_combination g*f

def archiveDividedPhysicalScale (F : Frame A b g) (p : Fin 6→Pair K) (h : K) (i : Fin 4) : K :=
  36*beta (F.u/g)*(g*(p (archiveOpeningIndex i)).z)^4*
    archivedTapScale g p h i*archiveDividedNodalScale F p i

theorem actual_divided_archive_row_scale (F : Frame A b g) (ng : g≠0)
    (p : Fin 6→Pair K) (rho : Pair K) (h : K) (i : Fin 4) (k : Fin 3)
    (valid : ∀j,(p j).x=(p j).z*nodes A (stageDeck F 6 (by decide) j))
    (live : beta (F.u/g)≠0) (num : rho.x=h*fifthNumerator F) (den : rho.z=h*fifthDenominator F) :
    let u:=F.t/g
    let v:=F.u/g
    let a:=forwardCoefficients u
    g^4*(archiveDividedColumnScale v k*
      archiveDividedRow g v a (archiveForwardEpsilon a) p rho i k)=
        archiveDividedPhysicalScale F p h i*scalarIncidenceRow F i k := by
  let x:=p (archiveOpeningIndex i)
  let q:=g*x.z
  let y:=x.z-x.x
  let C:=F.spine.node (firstFourSite i)
  let Y:=oppositeClock A g C
  let v:=F.u/g
  let u:=F.t/g
  let a:=forwardCoefficients u
  let r:=archivedTapScale g p h i
  let σ:=archiveDividedNodalScale F p i
  let M:=archiveDividedPhysicalScale F p h i
  let e:=archiveDividedE g v p i
  let f:=archiveParameterO g v p i
  let B:=archiveDividedBE v q y e f
  let Z:=archiveDividedZE v q y e f
  let E:=scalarAcceleratorRead F i
  let O:=scalarFollowerRead F i
  let L:=feed v*O-signedCorrection v Y*E
  let R:=quadraticMark (signedCoefficients v) Y*O-integratedStrictMark (signedCoefficients v) Y*E
  let aN:=archivedTapNumerator F p rho i
  let aW:=archivedTapMultiplier F p rho i
  let sN:=ordinaryTapNumerator F i
  let sW:=ordinaryTapMultiplier F i
  have y_eq : y=q*Y := by
    change x.z-x.x=q*Y
    rw [show x.x=x.z*nodes A C from valid (archiveOpeningIndex i)]
    change x.z-x.z*nodes A C=(g*x.z)*((1-nodes A C)/g)
    field_simp [ng]
  obtain ⟨en,fn⟩:=actual_divided_archive_nodal F ng p i valid
  change g^4*e=σ*E at en
  change g^4*f=q*σ*O at fn
  obtain ⟨bval,zval⟩:=archive_divided_brackets_scale v q y Y e f E O (g^4) σ y_eq live en fn
  change g^4*B=(6*beta v*q*σ)*L at bval
  change beta v*(g^4*Z)=(6*beta v*q^3*σ)*R at zval
  obtain ⟨N,W⟩:=actual_archive_tap_scale F ng p rho h i valid num den
  change aN=6*q^3*r*sN at N
  change aW=6*r*sW at W
  have scale : M=36*beta v*q^4*r*σ:=rfl
  have row : archiveDividedRow g v a (archiveForwardEpsilon a) p rho i=
      ![aN*B,aW*q*Z,aW*y*Z]:=rfl
  change g^4*(archiveDividedColumnScale v k*
    archiveDividedRow g v a (archiveForwardEpsilon a) p rho i k)=
      M*scalarIncidenceRow F i k
  rw [row]
  fin_cases k
  · change g^4*(1*(aN*B))=M*(sN*L)
    calc
      _=aN*(g^4*B):=by ring
      _=_:=by rw [N,bval,scale];ring
  · change g^4*(beta v*(aW*q*Z))=M*(sW*R)
    calc
      _=aW*q*(beta v*(g^4*Z)):=by ring
      _=_:=by rw [W,zval,scale];ring
  · change g^4*(beta v*(aW*y*Z))=M*(Y*(sW*R))
    calc
      _=aW*y*(beta v*(g^4*Z)):=by ring
      _=_:=by rw [W,zval,y_eq,scale];ring

theorem actual_divided_archive_four_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (p : Fin 6→Pair K) (rho : Pair K) (h : K)
    (valid : ∀j,(p j).x=(p j).z*nodes A (stageDeck F 6 (by decide) j))
    (num : rho.x=h*fifthNumerator F) (den : rho.z=h*fifthDenominator F)
    (pick : Fin 3→Fin 4) :
    let u:=F.t/g
    let v:=F.u/g
    let a:=forwardCoefficients u
    incidenceDet (fun j=>archiveDividedRow g v a (archiveForwardEpsilon a) p rho (pick j))=0 := by
  let v:=F.u/g
  let a:=forwardCoefficients (F.t/g)
  let P : Fin 3→Fin 3→K:=fun j=>archiveDividedRow g v a (archiveForwardEpsilon a) p rho (pick j)
  let S : Fin 3→Fin 3→K:=fun j=>scalarIncidenceRow F (pick j)
  let w : Fin 3→K:=fun j=>archiveDividedPhysicalScale F p h (pick j)
  let z:=archiveDividedColumnScale v
  have cells : (fun j k=>g^4*(z k*P j k))=(fun j k=>w j*S j k) :=
    funext (fun j=>funext (fun k=>actual_divided_archive_row_scale F ng p rho h (pick j) k
      valid opposite num den))
  have zero : incidenceDet S=0:=actual_scalar_four_minors F o lo ng hd clean sourceOnly opposite pick
  have e:=(incidenceDet_row_column_scale (fun _=>g^4) z P).symm.trans
    ((congrArg incidenceDet cells).trans (incidenceDet_row_scale w S))
  change (g^4*g^4*g^4)*(1*beta v*beta v)*incidenceDet P=
    (w 0*w 1*w 2)*incidenceDet S at e
  rw [zero,mul_zero] at e
  have g4 : g^4≠0:=pow_ne_zero 4 ng
  have bv : beta v≠0:=opposite
  exact (mul_eq_zero.mp e).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero g4 g4) g4) (mul_ne_zero (mul_ne_zero one_ne_zero bv) bv))

/-- Exact polynomial coefficients of the clean-source rows, with
the three original profile assumptions and every original fit.
Neither a fitted denominator nor a cofactor is cancelled. -/
theorem actual_clean_divided_four_minors (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (p : Fin 6→Pair K) (rho : Pair K) (h : K)
    (valid : ∀j,(p j).x=(p j).z*nodes A (stageDeck F 6 (by decide) j))
    (num : rho.x=h*fifthNumerator F) (den : rho.z=h*fifthDenominator F)
    (pick : Fin 3→Fin 4) :
    incidenceDet (fun j=>archiveDividedRow g (F.u/g) (archiveCleanForwardNumerator (F.t/g))
      (2+4*(F.t/g)) p rho (pick j))=0 := by
  let u:=F.t/g
  let v:=F.u/g
  let a:=forwardCoefficients u
  let ε:=archiveForwardEpsilon a
  obtain ⟨coef,eps⟩:=archive_clean_forward_polynomial u clean
  have row (i : Fin 4) :
      archiveDividedRow g v (archiveCleanForwardNumerator u) (2+4*u) p rho i=
        fun k=>2*archiveDividedRow g v a ε p rho i k := by
    rw [←coef,←eps]
    exact archive_divided_row_forward_scale g v 2 a ε p rho i
  have rows : (fun j=>archiveDividedRow g v (archiveCleanForwardNumerator u) (2+4*u) p rho (pick j))=
      (fun j k=>(2:K)*archiveDividedRow g v a ε p rho (pick j) k) :=
    funext (fun j=>row (pick j))
  change incidenceDet (fun j=>archiveDividedRow g v (archiveCleanForwardNumerator u)
    (2+4*u) p rho (pick j))=0
  rw [rows,incidenceDet_row_scale,actual_divided_archive_four_minors F o lo ng hd clean sourceOnly
    opposite p rho h valid num den pick,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
