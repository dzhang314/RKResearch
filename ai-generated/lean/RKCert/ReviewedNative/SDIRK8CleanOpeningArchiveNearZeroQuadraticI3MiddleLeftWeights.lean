module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftDotCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Shared exact front weights for both left-x dot arms.
The two components are in the basis 1, omega with omega^2=8.
The supplied weight lists are checked separately from the reads. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0 (a0 a1 a2 rearHop dotFour wedge)
open IntegralWord (mass)
open IntegerPolyRootReplay (ZP eval eval_add eval_sub eval_mul eval_scale eval_shift)

abbrev QuadraticI3OmegaTape := ZP×ZP

def quadraticI3OmAdd (p q : QuadraticI3OmegaTape) : QuadraticI3OmegaTape :=
  (IntegerPolyRootReplay.add p.1 q.1,IntegerPolyRootReplay.add p.2 q.2)

def quadraticI3OmSub (p q : QuadraticI3OmegaTape) : QuadraticI3OmegaTape :=
  (IntegerPolyRootReplay.sub p.1 q.1,IntegerPolyRootReplay.sub p.2 q.2)

def quadraticI3OmScale (c : ℤ) (p : QuadraticI3OmegaTape) : QuadraticI3OmegaTape :=
  (IntegerPolyRootReplay.scale c p.1,IntegerPolyRootReplay.scale c p.2)

def quadraticI3OmShift (p : QuadraticI3OmegaTape) (n : ℕ) : QuadraticI3OmegaTape :=
  (IntegerPolyRootReplay.shift p.1 n,IntegerPolyRootReplay.shift p.2 n)

def quadraticI3OmMul (p q : QuadraticI3OmegaTape) : QuadraticI3OmegaTape :=
  (IntegerPolyRootReplay.add (IntegerPolyRootReplay.mul p.1 q.1)
      (IntegerPolyRootReplay.scale 8 (IntegerPolyRootReplay.mul p.2 q.2)),
    IntegerPolyRootReplay.add (IntegerPolyRootReplay.mul p.1 q.2) (IntegerPolyRootReplay.mul p.2 q.1))

def quadraticI3OmegaHopCoeffs : Fin 4→ℤ×ℤ := ![(-8,-3),(10,5),(2,-4),(-4,2)]

def quadraticI3OmegaHopMonomial (i : Fin 4) (n : ℕ) : QuadraticI3OmegaTape :=
  let p:=quadraticI3OmegaHopCoeffs i
  quadraticI3OmShift ([p.1],[p.2]) n

def quadraticI3OmegaHopTape (i : Fin 4) : QuadraticI3OmegaTape :=
  quadraticI3OmegaHopMonomial i (3-i.val)

def quadraticI3OmegaFrontMomentTape (j : Fin 4) (s : ℕ) : QuadraticI3OmegaTape :=
  let f:=fun i : Fin 4=>quadraticI3OmScale (mass (i.val+j.val+s):ℤ) (quadraticI3OmegaHopTape i)
  quadraticI3OmAdd (quadraticI3OmAdd (quadraticI3OmAdd (f 0) (f 1)) (f 2)) (f 3)

def quadraticI3OmegaFrontStrictTape (j : Fin 4) : QuadraticI3OmegaTape :=
  quadraticI3OmSub (quadraticI3OmegaFrontMomentTape j 2)
    (quadraticI3OmShift (quadraticI3OmegaFrontMomentTape j 1) 1)

def quadraticI3OmegaFrontDeflatedTape (j : Fin 4) : QuadraticI3OmegaTape :=
  quadraticI3OmSub (quadraticI3OmSub (quadraticI3OmSub
      (quadraticI3OmScale 4 (quadraticI3OmegaFrontMomentTape j 1))
      (quadraticI3OmScale (3*(mass (0+j.val+2):ℤ)) (quadraticI3OmegaHopMonomial 0 2)))
    (quadraticI3OmScale (2*(mass (1+j.val+2):ℤ)) (quadraticI3OmegaHopMonomial 1 1)))
    (quadraticI3OmScale (mass (2+j.val+2):ℤ) (quadraticI3OmegaHopMonomial 2 0))

def quadraticI3OmegaFrontWeightTape (i : Fin 6) : QuadraticI3OmegaTape :=
  let k:=(quadraticC2Pair i).1
  let l:=(quadraticC2Pair i).2
  quadraticI3OmSub (quadraticI3OmMul (quadraticI3OmegaFrontStrictTape k) (quadraticI3OmegaFrontDeflatedTape l))
    (quadraticI3OmMul (quadraticI3OmegaFrontStrictTape l) (quadraticI3OmegaFrontDeflatedTape k))

def quadraticI3OmegaFrontWeightListFit (w : Fin 6→Fin 2→ZP) (i : Fin 6) : Prop :=
  (w i 0,w i 1)=quadraticI3OmegaFrontWeightTape i

section Ring
variable {R : Type*} [CommRing R]

def quadraticI3OmRead (t o : R) (p : QuadraticI3OmegaTape) : R := eval p.1 t+o*eval p.2 t

private theorem i3_om_add (t o : R) (p q : QuadraticI3OmegaTape) :
    quadraticI3OmRead t o (quadraticI3OmAdd p q)=quadraticI3OmRead t o p+quadraticI3OmRead t o q := by
  simp only [quadraticI3OmRead,quadraticI3OmAdd,eval_add]
  ring

private theorem i3_om_sub (t o : R) (p q : QuadraticI3OmegaTape) :
    quadraticI3OmRead t o (quadraticI3OmSub p q)=quadraticI3OmRead t o p-quadraticI3OmRead t o q := by
  simp only [quadraticI3OmRead,quadraticI3OmSub,eval_sub]
  ring

private theorem i3_om_scale (t o : R) (c : ℤ) (p : QuadraticI3OmegaTape) :
    quadraticI3OmRead t o (quadraticI3OmScale c p)=(c:R)*quadraticI3OmRead t o p := by
  simp only [quadraticI3OmRead,quadraticI3OmScale,eval_scale]
  ring

private theorem i3_om_shift (t o : R) (p : QuadraticI3OmegaTape) (n : ℕ) :
    quadraticI3OmRead t o (quadraticI3OmShift p n)=t^n*quadraticI3OmRead t o p := by
  simp only [quadraticI3OmRead,quadraticI3OmShift,eval_shift]
  ring

private theorem i3_om_mul (t o : R) (h : o^2=8) (p q : QuadraticI3OmegaTape) :
    quadraticI3OmRead t o (quadraticI3OmMul p q)=quadraticI3OmRead t o p*quadraticI3OmRead t o q := by
  simp only [quadraticI3OmRead,quadraticI3OmMul,eval_add,eval_mul,eval_scale,Int.cast_ofNat]
  linear_combination -(eval p.2 t*eval q.2 t)*h

private theorem i3_om_monomial_read (t o : R) (i : Fin 4) (n : ℕ) :
    quadraticI3OmRead t o (quadraticI3OmegaHopMonomial i n)=
      t^n*(((quadraticI3OmegaHopCoeffs i).1:R)+o*((quadraticI3OmegaHopCoeffs i).2:R)) := by
  rw [quadraticI3OmegaHopMonomial,i3_om_shift]
  simp [quadraticI3OmRead,IntegerPolyRootReplay.eval]

def QuadraticI3OmegaHeadsFit (u o : R) : Prop :=
  a0 (1:R) u=8+3*o ∧ a1 (1:R) u= -2-2*o ∧ a2 u= -4+2*o

private theorem i3_om_hop_read (t u o : R) (h : QuadraticI3OmegaHeadsFit u o) (i : Fin 4) :
    quadraticI3OmRead t o (quadraticI3OmegaHopTape i)=rearHop t u i := by
  have p : a0 t u=t^2*a0 (1:R) u := by simp [a0] <;> ring
  have q : a1 t u=t*a1 (1:R) u := by simp [a1] <;> ring
  fin_cases i <;>
    simp [quadraticI3OmegaHopTape,i3_om_monomial_read,quadraticI3OmegaHopCoeffs,
      rearHop,p,q,h.1,h.2.1,h.2.2] <;> ring

private theorem i3_om_front_moment_read (t u o : R) (h : QuadraticI3OmegaHeadsFit u o)
    (j : Fin 4) (s : ℕ) :
    quadraticI3OmRead t o (quadraticI3OmegaFrontMomentTape j s)=
      dotFour (rearHop t u) (fun i=>(mass (i.val+j.val+s):R)) := by
  simp only [quadraticI3OmegaFrontMomentTape,i3_om_add,i3_om_scale,Int.cast_natCast,i3_om_hop_read t u o h,dotFour]
  ring

private theorem i3_om_front_strict_read (t u o : R) (h : QuadraticI3OmegaHeadsFit u o) (j : Fin 4) :
    quadraticI3OmRead t o (quadraticI3OmegaFrontStrictTape j)=quadraticI3FrontStrict t u j := by
  simp only [quadraticI3OmegaFrontStrictTape,i3_om_sub,i3_om_shift,i3_om_front_moment_read t u o h,
    pow_one,quadraticI3FrontStrict,quadraticR0StrictMatrix,dotFour]
  ring

private theorem i3_om_front_deflated_read (t u o : R) (h : QuadraticI3OmegaHeadsFit u o) (j : Fin 4) :
    quadraticI3OmRead t o (quadraticI3OmegaFrontDeflatedTape j)=quadraticI3FrontClockDeflated t u j := by
  simp [quadraticI3OmegaFrontDeflatedTape,i3_om_sub,i3_om_scale,i3_om_front_moment_read t u o h,
    i3_om_monomial_read,quadraticI3OmegaHopCoeffs,quadraticI3FrontClockDeflated,quadraticR0MassMatrix,
    h.1,h.2.1,h.2.2] <;> ring

theorem quadratic_I3_left_weight_fit_of_lists (t a z : R) (ha : a^2=2) (homega : z^3-9*z=2*a)
    (w : Fin 6→Fin 2→ZP) (checked : ∀ i : Fin 6,quadraticI3OmegaFrontWeightListFit w i) :
    QuadraticI3LeftWeightFit t (1+a) z w := by
  let o:=z^3-9*z
  have h : QuadraticI3OmegaHeadsFit (1+a) o := quadratic_I3_left_heads_at_radical a z ha homega
  have ho : o^2=8 := by
    change (z^3-9*z)^2=8
    rw [homega]
    linear_combination 4*ha
  intro i
  change quadraticI3OmRead t o (w i 0,w i 1)=
    quadraticI3LeftFrontWeight t (1+a) (quadraticC2Pair i).1 (quadraticC2Pair i).2
  rw [show (w i 0,w i 1)=quadraticI3OmegaFrontWeightTape i from checked i]
  simp only [quadraticI3OmegaFrontWeightTape,i3_om_sub,i3_om_mul t o ho,
    i3_om_front_strict_read t (1+a) o h,i3_om_front_deflated_read t (1+a) o h,
    quadraticI3LeftFrontWeight,wedge]

end Ring

section Actual
open Polynomial
open VerticalHistorical (i38JetMk)

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_W0_I3_left_weights_of_lists (a b : K) (ha : a^2=2) (hb : b^2=3)
    (w : Fin 6→Fin 2→ZP) (checked : ∀ i : Fin 6,quadraticI3OmegaFrontWeightListFit w i) :
    let m:=i38JetMk K 14
    QuadraticI3LeftWeightFit (m X) (m (C (1+a))) (m (C (a+b))) w := by
  let m:=i38JetMk K 14
  let f:=m.comp (C:K→+*K[X])
  have h : (a+b)^3-9*(a+b)=2*a := by
    rw [mul_comm (2:K) a]
    exact (div_eq_iff (show (2:K)≠0 by norm_num)).mp (quadratic_coordinates_read a b ha hb).1
  have hA : (f a)^2=2 := by simpa only [map_pow,map_ofNat] using congrArg f ha
  have ho : (f (a+b))^3-9*f (a+b)=2*f a := by
    simpa only [map_pow,map_sub,map_mul,map_ofNat] using congrArg f h
  change QuadraticI3LeftWeightFit (m X) (f (1+a)) (f (a+b)) w
  rw [map_add,map_one]
  exact quadratic_I3_left_weight_fit_of_lists (m X) (f a) (f (a+b)) hA ho w checked

end Actual

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
