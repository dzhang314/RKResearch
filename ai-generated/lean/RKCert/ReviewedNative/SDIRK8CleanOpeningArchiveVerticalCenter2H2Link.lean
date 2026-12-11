module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualMinor
public import RKCert.ReviewedNative.IntegerQuadraticAffineWord
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! The original center-two H₂ complement, in the integral basis
1,sqrt(2), reduces to 4 X^12 times the already recorded monic h₂.
The only numerical check is a coefficientwise prime carry. This
module imports neither a whole quotient model nor the raw tensor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open NormalizedTable VerticalCenter2Coefficients
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine

/-- The literal H₂ from the exact original center-two tensor factor source. -/
def actualH2 : QL :=
  ⟨[0,0,0,0,0,0,0,0,0,0,0,0,-6673049784271503360,794434740467584204800,-44143859402220157009920,1524913707905233138483200,-36953594405418974702469120,681372716310379336921251840,-10517338100248480224997539840,157707210720746379752452915200,-2638849748522322901594433126400,47799570481954166924610895872000,-819076661909400024510221411942400,12152633540307614224783174847692800,-151030916960449071698852827889664000,1557342113541740953297005626523648000,-13289223476858424052553515819597824000,93699220461045346311240159112200192000,-544566052727380076161009523569459200000,2598632179225649407600205963313807360000,-10122612692933427246069236105132113920000,31925930503288491074264889119358320640000,-80616172813248570770129483974311936000000,160484612569064002523751076102511001600000,-246503098107088257341045104401029529600000,283203120069261055732416759638419046400000,-232219727000815958842195499588517888000000,126009084046565338753453817736462336000000,-39472440416844446234285483973672960000000,5173676537347992997387716488331264000000],[0,0,0,0,0,0,0,0,0,0,0,0,4718472273089003520,-561645028736111738880,31171140520356599562240,-1070807177534810766704640,25383737250361605189795840,-431803727472514075207925760,5008850728289006429436641280,-21949342964048736483803136000,-720248384783891749521693081600,25834795998881566705086313267200,-533977450210450708144919779737600,8382729342011086689860996982374400,-105988022951022188970205752852480000,1098656303982541880941501099278336000,-9390251455269498347150959397830656000,66241084379892644240857674868064256000,-385041193193479483263266411721523200000,1837474156655408389415492864295567360000,-7157725511202007277245880235133501440000,22575001627041185290516173719045406720000,-57004211937231600442800923762019532800000,113479739609426200481828748703196774400000,-174304003860955391377484104686423244800000,200254843749494652523355629862623641600000,-164204142964393323793104001195573248000000,89101877699508708599905761802321920000000,-27911230276759854855799888083419136000000,3658341762705857824564459276861440000000]⟩

def orientedH2 : ZP :=
  IntegerPolyRootReplay.add actualH2.1 (IntegerPolyRootReplay.scale 558 actualH2.2)

private def shiftedH2 : ZP :=
  IntegerPolyRootReplay.shift
    (IntegerPolyRootReplay.scale 4 VerticalCenter2Record.monicComplement) 12

private def h2Difference : ZP := IntegerPolyRootReplay.sub orientedH2 shiftedH2

private def primeCarry : ZP := h2Difference.map (fun c=>c/1031)

private theorem h2_integer_normalization :
    zeroed (IntegerPolyRootReplay.sub h2Difference (IntegerPolyRootReplay.scale 1031 primeCarry))=true := by
  decide

private def sqrt2Mod : {r : PointField // r*r=(2:ℤ)} := ⟨558,by decide⟩

@[no_expose] noncomputable def orientedBase : Base→+*PointField := Zsqrtd.lift (d:=2) sqrt2Mod

theorem oriented_base_sqrt : orientedBase (Zsqrtd.sqrtd:Base)=558 := by
  simp [orientedBase,Zsqrtd.lift_apply_apply,sqrt2Mod]

theorem oriented_base_opening : orientedBase (1+Zsqrtd.sqrtd:Base)=559 := by
  rw [map_add,map_one,oriented_base_sqrt]
  decide

theorem oriented_opening_read {R : Type*} [CommRing R] (f : PointField→+*R) :
    (f.comp orientedBase) (1+Zsqrtd.sqrtd:Base)=559 := by
  simp only [RingHom.comp_apply,oriented_base_opening,map_ofNat]

theorem actual_h2_recorded_read {R : Type*} [CommRing R] (f : PointField→+*R) (g : R) :
    semRead (f.comp orientedBase) g actualH2=
      (4:R)*g^12*IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g := by
  have eq:=eval_zeroed h2_integer_normalization g
  simp only [h2Difference,eval_sub,eval_scale,prime_int_zero f,zero_mul,sub_zero] at eq
  calc
    _=IntegerPolyRootReplay.eval orientedH2 g := by
      simp only [semRead,RingHom.comp_apply,oriented_base_sqrt,map_ofNat,orientedH2,
        eval_add,eval_scale,Int.cast_ofNat]
    _=IntegerPolyRootReplay.eval shiftedH2 g := sub_eq_zero.mp eq
    _=_ := by
      simp only [shiftedH2,eval_shift,eval_scale,Int.cast_ofNat]
      ring

private theorem two_unit {F : Type*} [Field F] (f : PointField→+*F) : IsUnit (2:F) := by
  have h : IsUnit (2:PointField) := isUnit_iff_exists_inv.mpr ⟨516,by decide⟩
  simpa only [map_ofNat] using h.map f

private theorem four_live {F : Type*} [Field F] (f : PointField→+*F) : (4:F)≠0 := by
  have h : IsUnit (4:PointField) := isUnit_iff_exists_inv.mpr ⟨258,by decide⟩
  have h' : IsUnit (4:F) := by simpa only [map_ofNat] using h.map f
  exact h'.ne_zero

/-- A live diagonal and the actual necessary minor exclude H₂.
The recorded monic complement need not be irreducible. -/
theorem h2_nonzero_of_vertical_minor {F : Type*} [Field F] (f : PointField→+*F) (g : F) (ng : g≠0)
    (zero : archiveVerticalMinor g (559:F) (2:F) ((3:Fin 4).succAbove)=0) :
    semRead (f.comp orientedBase) g actualH2≠0 := by
  intro hz
  rw [actual_h2_recorded_read f g] at hz
  have root : IntegerPolyRootReplay.eval VerticalCenter2Record.monicComplement g=0 :=
    (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (four_live f) (pow_ne_zero 12 ng))
  have unit:=actual_omitted_three_unit f g root
  have minor:=archive_center_minor_read (two_unit f) (2:Fin 3) g (559:F) (2:F) ((3:Fin 4).succAbove)
  rw [zero,mul_zero] at minor
  exact unit.ne_zero minor

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
