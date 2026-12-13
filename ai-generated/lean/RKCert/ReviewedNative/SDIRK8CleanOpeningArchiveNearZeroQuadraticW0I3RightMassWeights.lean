module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassOne
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only the small affine projected mass weights are fitted
here. The rear head is fixed at 1+a, but the front remains
the actual varying v carried by the shared power bank. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0 (a0 a1 a2 rearHop rearHead wedge)
open ArchiveQ0.ExteriorPencil (Kernels view)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W)
open IntegerPolyRootReplay (ZP eval eval_add eval_sub eval_mul eval_shift shift)
open IntegralWord (mass)

def quadraticI3RightRearHeads : Fin 3→QuadraticI3OmegaTape :=
  ![([8],[3]),([-2],[-2]),([-4],[2])]

def quadraticI3RightRearPairTapes : Fin 6→QuadraticI3OmegaTape :=
  let A:=quadraticI3RightRearHeads 0
  let B:=quadraticI3RightRearHeads 1
  let C:=quadraticI3RightRearHeads 2
  ![quadraticI3OmMul A A,quadraticI3OmMul A B,quadraticI3OmMul A C,
    quadraticI3OmMul B B,quadraticI3OmMul B C,quadraticI3OmMul C C]

def quadraticI3RightRearWeightTape (clock : Bool) (i : Fin 6) : QuadraticI3OmegaTape :=
  let S:=quadraticI3RightRearPairTapes
  let r:=if clock then
    (![quadraticI3OmScale (-1) (S 0),quadraticI3OmScale (-2) (S 1),quadraticI3OmScale (-3) (S 2),
        quadraticI3OmSub (quadraticI3OmAdd (S 1) (S 2)) (quadraticI3OmScale 2 (S 3)),
        quadraticI3OmSub (quadraticI3OmScale 2 (S 2)) (quadraticI3OmScale 3 (S 4)),
        quadraticI3OmSub (S 4) (quadraticI3OmScale 3 (S 5))] : Fin 6→QuadraticI3OmegaTape) i
    else
      (![quadraticI3OmScale (-1) (S 0),quadraticI3OmScale (-1) (S 1),quadraticI3OmScale (-1) (S 2),
        quadraticI3OmSub (S 2) (S 3),quadraticI3OmScale (-1) (S 4),
        quadraticI3OmScale (-1) (S 5)] : Fin 6→QuadraticI3OmegaTape) i
  quadraticI3OmShift r (quadraticC2Shift i)

def quadraticI3RightMassMomentTape (s : ℕ) (i : Fin 3) (j : Fin 4) : ZP :=
  let m:=fun k : ℕ=>[(mass (k+j.val+s):ℤ)]
  (![IntegerPolyRootReplay.sub (shift (m 1) 2) (shift (m 0) 3),
    IntegerPolyRootReplay.sub (shift (m 2) 1) (shift (m 1) 2),
    IntegerPolyRootReplay.sub (m 3) (shift (m 2) 1)] : Fin 3→ZP) i

def quadraticI3RightMassSymTape (k l : Fin 4) (i : Fin 6) : ZP :=
  let b:=fun x y : Fin 3=>IntegerPolyRootReplay.sub
    (IntegerPolyRootReplay.mul (quadraticI3RightMassMomentTape 2 x k) (quadraticI3RightMassMomentTape 1 y l))
    (IntegerPolyRootReplay.mul (quadraticI3RightMassMomentTape 2 x l) (quadraticI3RightMassMomentTape 1 y k))
  ![b 0 0,IntegerPolyRootReplay.add (b 0 1) (b 1 0),
    IntegerPolyRootReplay.add (b 0 2) (b 2 0),b 1 1,IntegerPolyRootReplay.add (b 1 2) (b 2 1),b 2 2] i

def quadraticI3RightOmScalarTape (p : QuadraticI3OmegaTape) (q : ZP) : QuadraticI3OmegaTape :=
  (IntegerPolyRootReplay.mul p.1 q,IntegerPolyRootReplay.mul p.2 q)

def quadraticI3RightMassWeightFullTape (clock : Bool) (i : Fin 6) : QuadraticI3OmegaTape :=
  let m:=fun k : Fin 6=>quadraticI3RightOmScalarTape (quadraticI3RightRearWeightTape clock k)
    (quadraticI3RightMassSymTape (quadraticC2Pair k).1 (quadraticC2Pair k).2 i)
  quadraticI3OmAdd (quadraticI3OmAdd (quadraticI3OmAdd
    (quadraticI3OmAdd (quadraticI3OmAdd (m 0) (m 1)) (m 2)) (m 3)) (m 4)) (m 5)

def QuadraticI3RightMassWeightTapeFit (clock : Bool) (w : Fin 6→Fin 2→ZP) (i : Fin 6) : Prop :=
  quadraticI3OmShift (w i 0,w i 1) (quadraticC2Shift i)=quadraticI3RightMassWeightFullTape clock i

section Ring
variable {R : Type*} [CommRing R]

def quadraticI3RightRearKernel (clock : Bool) (g u : R) : Kernels R :=
  if clock then quadraticI3RearClockDeflated g (quadraticI3RearPairs u) else W g u

private theorem i3_right_mass_moment_read (g : R) (s : ℕ) (i : Fin 3) (j : Fin 4) :
    eval (quadraticI3RightMassMomentTape s i j) g=quadraticI3FrontMomentRows g s i j := by
  fin_cases i <;> simp [quadraticI3RightMassMomentTape,quadraticI3FrontMomentRows,eval_sub,eval_shift,
    IntegerPolyRootReplay.eval] <;> ring

private theorem i3_right_mass_sym_read (g : R) (k l : Fin 4) (i : Fin 6) :
    eval (quadraticI3RightMassSymTape k l i) g=
      quadraticI3SymmetricFrontCoeffs (quadraticI3FrontMomentRows g 2) (quadraticI3FrontMomentRows g 1) k l i := by
  fin_cases i <;> simp [quadraticI3RightMassSymTape,quadraticI3SymmetricFrontCoeffs,eval_add,eval_sub,eval_mul,
    i3_right_mass_moment_read,wedge]

private theorem i3_right_om_scalar (g o : R) (p : QuadraticI3OmegaTape) (q : ZP) :
    quadraticI3OmRead g o (quadraticI3RightOmScalarTape p q)=quadraticI3OmRead g o p*eval q g := by
  simp only [quadraticI3RightOmScalarTape,quadraticI3OmRead,eval_mul]
  ring

private theorem i3_right_W_stencil (g u : R) (i : Fin 6) :
    W g u (quadraticC2Pair i).1 (quadraticC2Pair i).2=
      quadraticScaledW g (quadraticI3RearPairs u) (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  have a : a0 g u=g^2*a0 (1:R) u := by simp [a0] <;> ring
  have b : a1 g u=g*a1 (1:R) u := by simp [a1] <;> ring
  fin_cases i <;> simp [W,view,wedge,rearHop,rearHead,quadraticScaledW,quadraticI3RearPairs,
    quadraticC2Pair,quadraticSkew,a,b] <;> ring

private theorem i3_right_rear_weight_read (g u o : R) (heads : QuadraticI3OmegaHeadsFit u o) (ho : o^2=8)
    (clock : Bool) (i : Fin 6) :
    quadraticI3OmRead g o (quadraticI3RightRearWeightTape clock i)=
      quadraticI3RightRearKernel clock g u (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  have A : quadraticI3OmRead g o (quadraticI3RightRearHeads 0)=a0 (1:R) u := by
    rw [heads.1]
    simp [quadraticI3RightRearHeads,quadraticI3OmRead,IntegerPolyRootReplay.eval] <;> ring
  have B : quadraticI3OmRead g o (quadraticI3RightRearHeads 1)=a1 (1:R) u := by
    rw [heads.2.1]
    simp [quadraticI3RightRearHeads,quadraticI3OmRead,IntegerPolyRootReplay.eval] <;> ring
  have C : quadraticI3OmRead g o (quadraticI3RightRearHeads 2)=a2 u := by
    rw [heads.2.2]
    simp [quadraticI3RightRearHeads,quadraticI3OmRead,IntegerPolyRootReplay.eval] <;> ring
  cases clock
  · change _=W g u (quadraticC2Pair i).1 (quadraticC2Pair i).2
    rw [i3_right_W_stencil g u i]
    fin_cases i <;> simp [quadraticI3RightRearWeightTape,quadraticI3RightRearPairTapes,quadraticI3RearPairs,quadraticScaledW,
      i3_om_shift,i3_om_sub,i3_om_scale,i3_om_mul g o ho,quadraticC2Pair,quadraticC2Shift,quadraticSkew,A,B,C] <;> ring
  · fin_cases i <;> simp [quadraticI3RightRearKernel,quadraticI3RightRearWeightTape,
      quadraticI3RightRearPairTapes,quadraticI3RearPairs,quadraticI3RearClockDeflated,
      i3_om_shift,i3_om_add,i3_om_sub,i3_om_scale,i3_om_mul g o ho,quadraticC2Pair,quadraticC2Shift,
      quadraticSkew,A,B,C] <;> ring

theorem quadratic_I3_right_mass_weights_of_lists (g a z : R) (ha : a^2=2) (homega : z^3-9*z=2*a)
    (clock : Bool) (w : Fin 6→Fin 2→ZP) (checked : ∀ i,QuadraticI3RightMassWeightTapeFit clock w i) :
    QuadraticI3RightWeightFit g z w (quadraticI3FrontMassBank g (quadraticI3RightRearKernel clock g (1+a))) := by
  let o:=z^3-9*z
  have h : QuadraticI3OmegaHeadsFit (1+a) o := quadratic_I3_left_heads_at_radical a z ha homega
  have ho : o^2=8 := by
    change (z^3-9*z)^2=8
    rw [homega]
    linear_combination 4*ha
  intro i
  change g^(quadraticC2Shift i)*quadraticI3OmRead g o (w i 0,w i 1)=_
  rw [←i3_om_shift,show quadraticI3OmShift (w i 0,w i 1) (quadraticC2Shift i)=
    quadraticI3RightMassWeightFullTape clock i from checked i]
  simp only [quadraticI3RightMassWeightFullTape,i3_om_add,i3_right_om_scalar,
    i3_right_rear_weight_read g (1+a) o h ho,i3_right_mass_sym_read,quadraticI3FrontMassBank,
    quadraticI3FrontPairBank,quadratic_c2_contract_pairs,quadraticC2Sum]

end Ring

section Actual
open Polynomial
open VerticalHistorical (i38JetMk)

theorem actual_quadratic_W0_I3_right_mass_weights_of_lists {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (clock : Bool) (w : Fin 6→Fin 2→ZP)
    (checked : ∀ i,QuadraticI3RightMassWeightTapeFit clock w i) :
    let m:=i38JetMk K 15
    let g:=m X
    QuadraticI3RightWeightFit g (m (C (a+b))) w
      (quadraticI3FrontMassBank g (quadraticI3RightRearKernel clock g (m (C (1+a))))) := by
  let m:=i38JetMk K 15
  let f:=m.comp (C:K→+*K[X])
  have h : (a+b)^3-9*(a+b)=2*a := by
    rw [mul_comm (2:K) a]
    exact (div_eq_iff (show (2:K)≠0 by norm_num)).mp (quadratic_coordinates_read a b ha hb).1
  have hA : (f a)^2=2 := by simpa only [map_pow,map_ofNat] using congrArg f ha
  have ho : (f (a+b))^3-9*f (a+b)=2*f a := by
    simpa only [map_pow,map_sub,map_mul,map_ofNat] using congrArg f h
  change QuadraticI3RightWeightFit (m X) (f (a+b)) w
    (quadraticI3FrontMassBank (m X) (quadraticI3RightRearKernel clock (m X) (f (1+a))))
  rw [map_add f 1 a,map_one]
  exact quadratic_I3_right_mass_weights_of_lists (m X) (f a) (f (a+b)) hA ho clock w checked

end Actual

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
