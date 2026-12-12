module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MarkedCubeMinor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MarkedCubeFourthPair
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FourthParameterScale

@[expose] public section

/-! Transfer the already cleared slot-four identity through
the abstract determinant scaling law. In particular no actual
incidence polynomial is normalized or evaluated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut VerticalCenter2Suffix
open VerticalCenter2Model (rawGate)
open _root_.RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment.PrincipalPower

variable {R : Type*} [CommRing R]

def centerZeroFurtherDeck (g u v h0 h1 : R) : Fin 6→Pair R :=
  putFourth (centerZeroCubeDeck g u v h0 h1) (centerZeroFurtherFourth g u v h0 h1)

private theorem replace_fourth_weight_eq (s t : R) (p : Fin 6→Pair R) (q : Pair R)
    (m : archiveScalePair s (p 4)=archiveScalePair t q) :
    weightFourth s p=weightFourth t (putFourth p q) := by
  funext j
  by_cases h : j=4
  · subst j
    change archiveScalePair s (p 4)=archiveScalePair t q
    exact m
  · simp only [weightFourth,putFourth,ite_eq_right h]

private theorem abstract_weight_transfer (D : (Fin 6→Pair R)→R)
    (law : ∀ s p,D (weightFourth s p)=s^3*D p)
    (s t : R) (p q : Fin 6→Pair R) (e : weightFourth s p=weightFourth t q) :
    s^3*D p=t^3*D q :=
  (law s p).symm.trans ((congrArg D e).trans (law t q))

private theorem add_slot_cube_factor (v s m d e : R) (initial : m=v^27*d)
    (extra : s^3*d=(v^3)^3*e) :
    s^3*m=v^36*e := calc
  _=s^3*(v^27*d) := by rw [initial]
  _=v^27*(s^3*d) := mul_left_comm _ _ _
  _=v^27*((v^3)^3*e) := by rw [extra]
  _=_ := by rw [←mul_assoc,←pow_mul,←pow_add]

/-- Conditional cleared total power V³⁶. The scalar on the left
is R₂³ because only slot 4 is additionally weighted. -/
theorem center_zero_actual_minor_further_cleared [IsDomain R] (g u v h0 h1 : R)
    (puncture : v≠0) (e0 : archiveRawNormalizedR g u v 0=v^3*h0)
    (e1 : archiveRawNormalizedR g u v 1=v^3*h1) (actual : rawGate g u v=0) :
    (archiveRawNormalizedR g u v 2)^3*archiveCenterMinor 0 g u v ((3:Fin 4).succAbove)=
      v^36*incidenceDet (factoredOrdinaryRow 0 (v^3) g v (archiveCleanForwardNumerator u)
        (2+4*u) (centerZeroFurtherDeck g u v h0 h1) (centerZeroDefect g u v)) := by
  let D (p : Fin 6→Pair R) := incidenceDet (factoredOrdinaryRow 0 (v^3) g v
    (archiveCleanForwardNumerator u) (2+4*u) p (centerZeroDefect g u v))
  let r:=archiveRawNormalizedR g u v
  let p:=centerZeroCubeDeck g u v h0 h1
  let q:=centerZeroFurtherDeck g u v h0 h1
  have law (s : R) (z : Fin 6→Pair R) : D (weightFourth s z)=s^3*D z :=
    factored_ordinary_fourth_det_scale 0 s (v^3) g v (archiveCleanForwardNumerator u)
      (2+4*u) z (centerZeroDefect g u v)
  have h : weightFourth (r 2) p=weightFourth (v^3) q :=
    replace_fourth_weight_eq (r 2) (v^3) p (centerZeroFurtherFourth g u v h0 h1)
      (center_zero_cube_fourth_pair_cleared g u v h0 h1 puncture e0 e1 actual)
  have initial : archiveCenterMinor 0 g u v ((3:Fin 4).succAbove)=v^27*D p :=
    center_zero_actual_minor_cube_factor g u v h0 h1 e0 e1
  exact add_slot_cube_factor v (r 2) _ (D p) (D q) initial
    (abstract_weight_transfer D law (r 2) (v^3) p q h)

/-- Remove R₂³ from the cleared statement only after its unit
has been independently proved at the actual moving point. -/
theorem center_zero_actual_minor_pow36_dvd [IsDomain R] (g u v h0 h1 : R)
    (puncture : v≠0) (e0 : archiveRawNormalizedR g u v 0=v^3*h0)
    (e1 : archiveRawNormalizedR g u v 1=v^3*h1) (actual : rawGate g u v=0)
    (unit : IsUnit (archiveRawNormalizedR g u v 2)) :
    v^36∣archiveCenterMinor 0 g u v ((3:Fin 4).succAbove) := by
  apply dvd_mul_unit_cancel (unit.pow 3)
  exact ⟨_,center_zero_actual_minor_further_cleared g u v h0 h1 puncture e0 e1 actual⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
