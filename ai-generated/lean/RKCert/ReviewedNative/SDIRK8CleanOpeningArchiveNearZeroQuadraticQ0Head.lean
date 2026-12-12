module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ThreeSamples
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3SampleFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first actual primitive cofactor slot at either quadratic
centre is exactly zero, before any jet arithmetic. Only the two
crossed exterior kernels enter the signed determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0 (a0 a1 a2 rearGuard rearHop rearHead cut wedge)
open ArchiveQ0.ExteriorPencil (Kernels Y view addKernel)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (wScale jScale archive_rear_slots)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)
open RKResearch.Certified.PolynomialFourColumnGuard
open RKResearch.Certified.FiniteBranchSeparation

variable {R : Type*} [CommRing R]

def quadraticCross (g v : R) : Kernels R :=
  subKernel (scaleKernel (wScale v) (J g v)) (scaleKernel (jScale v) (W g v))

def quadraticCrossE13 : Kernels R :=
  ![![0,0,0,0],![0,0,0,1],![0,0,0,0],![0,-1,0,0]]

def quadraticCrossDiscriminant (v : R) : R := 2*v^2-6*v+3

def quadraticCrossFirst (v : R) : R :=
  16*(v-1)^2*(v-2)^2*quadraticCrossDiscriminant v

def quadraticCrossSecond (g v : R) : Kernels R :=
  let a := a0 (1:R) v
  let b := a1 (1:R) v
  let c := a2 v
  let w := wScale v
  let j := jScale v
  let h01 := g^2*(w*(-4*v)+j*a^2)
  let h02 := g*(w*(4*(2*v-1))+j*a*b)
  let h03 := w*(-4*(v-1))+j*a*c
  let h12 := w*(-12*(v-1))-j*(a*c-b^2)
  ![![0,h01,h02,h03],![-h01,0,h12,0],![-h02,-h12,0,0],![-h03,0,0,0]]

/-- The sole degree-one slot is the signed 13-polar (and its
opposite). It carries the literal quadratic centre equation. -/
theorem quadratic_cross_shape (g v : R) :
    quadraticCross g v=addKernel (scaleKernel (g^2) (quadraticCrossSecond g v))
      (scaleKernel (g*quadraticCrossFirst v) quadraticCrossE13) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticCross,quadraticCrossSecond,quadraticCrossFirst,quadraticCrossDiscriminant,
      quadraticCrossE13,addKernel,subKernel,scaleKernel,wScale,jScale,W,J,view,wedge,
      baseHop,reducedClock,rearHop,rearHead,a0,a1,a2] <;> ring

variable {K : Type*} [Field K]

private theorem quadratic_cross_left_split (u : K[X]) :
    ∃ P : Kernels K[X],quadraticCross (X:K[X]) u=scaleKernel X P := by
  refine ⟨addKernel (scaleKernel X (quadraticCrossSecond X u))
    (scaleKernel (quadraticCrossFirst u) quadraticCrossE13),?_⟩
  rw [quadratic_cross_shape]
  funext i j
  simp only [addKernel,scaleKernel]
  ring

private theorem quadratic_cross_right_split (v : K[X])
    (face : quadraticCrossDiscriminant (v.coeff 0)=0) :
    ∃ P : Kernels K[X],quadraticCross (X:K[X]) v=scaleKernel (X^2) P := by
  have c : (quadraticCrossDiscriminant v).coeff 0=0 := by
    rw [coeff_zero_eq_eval_zero]
    change (evalRingHom (0:K)) (quadraticCrossDiscriminant v)=0
    simpa only [quadraticCrossDiscriminant,map_add,map_sub,map_pow,map_mul,map_ofNat,
      coe_evalRingHom,←coeff_zero_eq_eval_zero] using face
  obtain ⟨r,hr⟩:=X_dvd_iff.mpr c
  refine ⟨addKernel (quadraticCrossSecond X v)
    (scaleKernel (16*(v-1)^2*(v-2)^2*r) quadraticCrossE13),?_⟩
  rw [quadratic_cross_shape]
  funext i j
  simp only [quadraticCrossFirst,addKernel,scaleKernel,hr]
  ring

private theorem actual_q0_times_X_sq (u v : K[X]) (live : rearGuard u*rearGuard v≠0) :
    (X:K[X])^2*archiveSectionCofactors (X:K[X]) u v 0=
      cofactors (normalized (X:K[X]) u v) 0 := by
  let g : K[X]:=X
  have raw : archivedRawClockCofactors g u v=cofactors (archiveColumns g u v) := by
    funext i
    fin_cases i <;> rfl
  have r : archivedRawClockCofactors g u v 0=
      g^2*(rearGuard u*rearGuard v)*cofactors (normalized g u v) 0 := by
    rw [raw,cofactors_shift (cut g u) (cut g v) (archiveColumns g u v),
      archive_normalized_columns g u v (archive_rear_slots g u v),cofactors_guard_columns]
    change g^2*rearGuard u*rearGuard v*cofactors (normalized g u v) 0=_
    rw [mul_assoc (g^2)]
  have f : g^2*(rearGuard u*rearGuard v)*(g^2*archiveSectionCofactors g u v 0)=
      archivedRawClockCofactors g u v 0 := by
    rw [archive_section_factor,archiveSectionGuard]
    ring
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (X_ne_zero (R:=K))) live) (f.trans r)

/-- Stock constant q0 vanishes for every polynomial path with
this actual centre. No dependence on slope or tail is needed. -/
theorem actual_quadratic_q0_constant_zero_of_guard (u v : K[X])
    (face : quadraticCrossDiscriminant (v.coeff 0)=0)
    (live : rearGuard u*rearGuard v≠0)
    (wLive : (wScale u*wScale v).coeff 0≠0) :
    (archiveSectionCofactors (X:K[X]) u v 0).coeff 0=0 := by
  let g : K[X]:=X
  let A := Y g (W g u) (J g v)
  let B := Y g (J g u) (W g v)
  let E := Y g (W g u) (W g v)
  let C1 := Y g (W g u) (quadraticCross g v)
  let C2 := Y g (quadraticCross g u) (W g v)
  have s1 : C1=subColumn (scale (wScale v) A) (scale (jScale v) E) := by
    dsimp only [C1,A,E,quadraticCross]
    rw [Y_sub_right,Y_scale_right,Y_scale_right]
  have s2 : C2=subColumn (scale (wScale u) B) (scale (jScale u) E) := by
    dsimp only [C2,B,E,quadraticCross]
    rw [Y_sub_left,Y_scale_left,Y_scale_left]
  have join : Segre.det C1 C2 E=(wScale u*wScale v)*cofactors (normalized g u v) 0 := by
    rw [s1,s2]
    change Segre.det (subColumn (scale (wScale v) A) (scale (jScale v) E))
        (subColumn (scale (wScale u) B) (scale (jScale u) E)) E=
      (wScale u*wScale v)*Segre.det (scale (-1) A) (scale (-1) B) E
    simp only [Segre.det,subColumn,scale]
    ring
  obtain ⟨P,hP⟩:=quadratic_cross_left_split u
  obtain ⟨Q,hQ⟩:=quadratic_cross_right_split v face
  have order : (X:K[X])^3∣Segre.det C1 C2 E := by
    change (X:K[X])^3∣Segre.det (Y X (W X u) (quadraticCross X v))
      (Y X (quadraticCross X u) (W X v)) E
    rw [hQ,hP,Y_scale_right,Y_scale_left]
    let D := Y (X:K[X]) (W X u) Q
    let F := Y (X:K[X]) P (W X v)
    refine ⟨Segre.det D F E,?_⟩
    change Segre.det (scale (X^2) D) (scale X F) E=X^3*Segre.det D F E
    simp only [Segre.det,scale]
    ring
  rw [join] at order
  have det := X_pow_dvd_of_trailing_mul _ _ wLive 3 order
  change (X:K[X])^3∣cofactors (normalized (X:K[X]) u v) 0 at det
  rw [←actual_q0_times_X_sq u v live] at det
  change (X:K[X])^(2+1)∣X^2*archiveSectionCofactors (X:K[X]) u v 0 at det
  rw [pow_add,pow_one] at det
  exact X_dvd_iff.mp ((mul_dvd_mul_iff_left (pow_ne_zero 2 X_ne_zero)).mp det)

variable [CharZero K]

private theorem unrestricted_scalar_guards (x : K) (h0 : x≠0) (h1 : x≠1) (h2 : x≠2) :
    rearGuard x≠0 ∧ wScale x≠0 := by
  have m1 : x-1≠0 := sub_ne_zero.mpr h1
  have m2 : x-2≠0 := sub_ne_zero.mpr h2
  constructor
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h0) (pow_ne_zero 2 m1)) m2
  · exact neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 m1)) m2))

theorem actual_quadratic_q0_constant_zero (a b w : K) (ha : a^2=2) (hb : b^2=3) (jet : K[X]) :
    (archiveSectionCofactors (X:K[X]) (C (1+a))
      (quadraticJetCentre b jet+C w*(X:K[X])^19) 0).coeff 0=0 := by
  let u : K := 1+a
  let c : K := (3+b)/2
  let U : K[X] := C u
  let V : K[X] := quadraticJetCentre b jet+C w*(X:K[X])^19
  have uRel : u^2-2*u-1=0 := by unfold u; linear_combination ha
  have cRel : quadraticCrossDiscriminant c=0 := by
    unfold quadraticCrossDiscriminant c
    linear_combination (1/2:K)*hb
  have u0 : u≠0 := by intro h; rw [h] at uRel; norm_num at uRel
  have u1 : u≠1 := by intro h; rw [h] at uRel; norm_num at uRel
  have u2 : u≠2 := by intro h; rw [h] at uRel; norm_num at uRel
  have c0 : c≠0 := by intro h; rw [h] at cRel; norm_num [quadraticCrossDiscriminant] at cRel
  have c1 : c≠1 := by intro h; rw [h] at cRel; norm_num [quadraticCrossDiscriminant] at cRel
  have c2 : c≠2 := by intro h; rw [h] at cRel; norm_num [quadraticCrossDiscriminant] at cRel
  have gu := unrestricted_scalar_guards u u0 u1 u2
  have gv := unrestricted_scalar_guards c c0 c1 c2
  let e:=evalRingHom (0:K)
  have eu : e U=u := eval_C
  have ev : e V=c := by
    simp [e,V,quadraticJetCentre,c]
  have face : quadraticCrossDiscriminant (V.coeff 0)=0 := by
    rw [coeff_zero_eq_eval_zero]
    change quadraticCrossDiscriminant (e V)=0
    rw [ev]
    exact cRel
  have live : rearGuard U*rearGuard V≠0 := by
    intro h
    have m := congrArg e h
    simp only [rearGuard,map_mul,map_pow,map_sub,map_one,map_ofNat,map_zero,eu,ev] at m
    exact mul_ne_zero gu.1 gv.1 m
  have liveW : (wScale U*wScale V).coeff 0≠0 := by
    rw [coeff_zero_eq_eval_zero]
    change e (wScale U*wScale V)≠0
    simpa only [wScale,a2,map_mul,map_neg,map_pow,map_sub,map_one,map_ofNat,eu,ev] using
      (mul_ne_zero gu.2 gv.2)
  exact actual_quadratic_q0_constant_zero_of_guard U V face live liveW

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
