module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalJointUnits
import Mathlib.Tactic.Ring

@[expose] public section

/-! Nonvanishing of the exact literal center-zero terminal determinant.
The two scalar reads and their joint inverse have already been checked.
No assertion about the lift or the original minor is used in this leaf. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open NormalizedTable (PointField)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0Deck
open VerticalCenter2Suffix (ordinaryPair centerTwoClockDelta)
open VerticalCenter2Coefficients (prime_int_zero)
open VerticalCenter0MomentModel (projectedHeadMu read_scaled_compact_S_mul_mu)
open VerticalCenter0TerminalData

theorem literal_center_zero_terminal_nonzero {F : Type*} [Field F]
    (f : PointField→+*F) (x : F) (nx : x≠0)
    (clean : (559:F)^2=1+2*559) (root : centerZeroCubic (559:F) x=0)
    (r₀ : archiveRawNormalizedR x (559:F) 0 0=0)
    (r₂ : archiveRawNormalizedR x (559:F) 0 2≠0) :
    literalCenterZeroTerminalDet x (559:F)
      (centerZeroTerminalB x) (centerZeroTerminalN x)≠0 := by
  let r:=archiveRawNormalizedR x (559:F) 0
  let B:=centerZeroTerminalB x
  let N:=centerZeroTerminalN x
  let p:=literalCenterZeroTerminalDeck x (559:F) B N
  let d:=2*x*r 2
  let ε : F:=2+4*559
  let Δ:=centerTwoClockDelta (ordinaryPair p)
  let T:=centerZeroClockTrace x (559:F) (ordinaryPair p)
  let L:=-((16*d)^3)*(centerZeroFullBare x p)^3*ε^2*x
  have liveR₂ : r 2≠0 := r₂
  have prime : (1031:F)=0 := by
    simpa only [Int.cast_ofNat] using prime_int_zero f
  have live12 : (12:F)≠0 := by
    intro dead
    have inverse : (12:F)*86=1 := calc
      (12:F)*86=(1:F)+1031 := by ring
      _=1 := by rw [prime,add_zero]
    rw [dead,zero_mul] at inverse
    exact zero_ne_one inverse
  have live2 : (2:F)≠0 := by
    intro dead
    apply live12
    calc
      (12:F)=2*6 := by ring
      _=0 := by rw [dead,zero_mul]
  have live16 : (16:F)≠0 := by
    rw [show (16:F)=(2:F)^4 by ring]
    exact pow_ne_zero 4 live2
  have liveU : (559:F)≠0 := by
    intro dead
    rw [dead,pow_two,zero_mul,mul_zero,add_zero] at clean
    exact zero_ne_one clean
  have eps : ε=2*(559:F)^2 := calc
    _=2*(1+2*559) := by dsimp only [ε]; ring
    _=_ := congrArg (fun z : F=>2*z) clean.symm
  have liveEps : ε≠0 := by
    rw [eps]
    exact mul_ne_zero live2 (pow_ne_zero 2 liveU)
  have mu : N*IntegerPolyRootReplay.eval projectedHeadMu x=(12:F) :=
    read_scaled_compact_S_mul_mu f x root
  have liveN : N≠0 := by
    intro dead
    rw [dead,zero_mul] at mu
    exact live12 mu.symm
  obtain ⟨unitClock,unitWord⟩:=center_zero_terminal_residue_units f x root
  have wordRead : centerZeroFullBare x p=
      N*r 2*IntegerPolyRootReplay.eval wordRemainder x :=
    literal_center_zero_terminal_word_read f x root r₀
  have liveWord : centerZeroFullBare x p≠0 := by
    intro dead
    exact (mul_ne_zero (mul_ne_zero liveN liveR₂) unitWord.ne_zero)
      (wordRead.symm.trans dead)
  have clockRead : Δ*T=N^3*x^3*(559:F)*IntegerPolyRootReplay.eval clockRemainder x :=
    literal_center_zero_terminal_clock_read f x B N clean root
  have liveClock : Δ*T≠0 := by
    intro dead
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 liveN)
      (pow_ne_zero 3 nx)) liveU) unitClock.ne_zero) (clockRead.symm.trans dead)
  have liveD : d≠0 := mul_ne_zero (mul_ne_zero live2 nx) liveR₂
  have liveLead : L≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 3 (mul_ne_zero live16 liveD)))
      (pow_ne_zero 3 liveWord)) (pow_ne_zero 2 liveEps)) nx
  have fact : literalCenterZeroTerminalDet x (559:F) B N=L*Δ*T :=
    literal_center_zero_terminal_det_factor x (559:F) B N
  intro dead
  apply (mul_ne_zero liveLead liveClock)
  calc
    _=L*Δ*T := (mul_assoc L Δ T).symm
    _=literalCenterZeroTerminalDet x (559:F) B N := fact.symm
    _=0 := dead

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
