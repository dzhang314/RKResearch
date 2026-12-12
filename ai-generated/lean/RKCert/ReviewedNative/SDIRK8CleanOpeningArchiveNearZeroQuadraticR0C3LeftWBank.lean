module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0ClockPolarBank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Actual left W at the clean opening u=1+a, and the positive
column-three sign. The W packet interprets negated fitted left
weights without changing its already checked negative program.
The first specialization is c3.a only. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels contract exteriorValue)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W scaleKernel)
open IntegerPolyRootReplay (ZP eval)

variable {R : Type*} [CommRing R]

def quadraticW0LeftW (g a : R) : Kernels R :=
  quadraticSkew (g^4*(-136-96*a)) (g^3*(64+44*a)) (g^2*(-16-8*a))
    (g^2*(-20-8*a)) (g*(24-8*a)) (-48+32*a)

theorem quadratic_r0_left_W (g a : R) (ha : a^2=2) :
    W g (1+a)=quadraticW0LeftW g a := by
  have A : quadraticScaledHeadA (1:R) ((1+a)^2) ((1+a)^3)=8+6*a := by
    unfold quadraticScaledHeadA
    linear_combination (4+2*a)*ha
  have B : quadraticScaledHeadB (1:R) (1+a) ((1+a)^2) ((1+a)^3)=-2-4*a := by
    unfold quadraticScaledHeadB
    linear_combination (-2-4*a)*ha
  have C : 2*quadraticScaledHeadHalfC (1:R) (1+a) ((1+a)^2) ((1+a)^3)=-4+4*a := by
    unfold quadraticScaledHeadHalfC
    linear_combination (2*a-2)*ha
  have pairs : quadraticScaledWPairs (1:R) (1+a) ((1+a)^2) ((1+a)^3)=
      ![136+96*a,-64-44*a,16+8*a,36+16*a,-24+8*a,48-32*a] := by
    funext i
    fin_cases i <;> simp [quadraticScaledWPairs,A,B,C]
    · linear_combination (36:R)*ha
    · linear_combination (-24:R)*ha
    · linear_combination (24:R)*ha
    · linear_combination (16:R)*ha
    · linear_combination (-16:R)*ha
    · linear_combination (16:R)*ha
  have fit : quadraticScaledW g (quadraticScaledWPairs (1:R) (1+a) ((1+a)^2) ((1+a)^3))=
      W g (1+a) := by
    calc
      _=scaleKernel (1:R) (W g (1+a)) := by
        simpa only [one_pow,one_mul] using quadratic_scaled_W g (1:R) (1+a)
      _=_ := by
        funext i j
        change (1:R)*W g (1+a) i j=W g (1+a) i j
        exact one_mul _
  rw [←fit,pairs]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticScaledW,quadraticW0LeftW,quadraticSkew] <;> ring

theorem quadratic_w0_column3_strict_double (g a d V₁ : R) (ha : a^2=2) (s : Fin 6→R) :
    2*(quadraticScaledColumns g (1+a) d V₁ s 3).a=
      contract (fun k l=>
        (2*quadraticR0PairWeight (quadraticR0StrictMatrix g) (quadraticW0LeftW g a) k l)*
          quadraticScaledW g s k l) := by
  change 2*exteriorValue (wordBasis g [none]) (W g (1+a)) (quadraticScaledW g s)=_
  rw [quadratic_r0_strict_word_basis,quadratic_r0_left_W g a ha,quadratic_r0_exterior_projected]
  simp only [contract]
  ring

/-- A stored negative left weight is the signed packet for a
positive stock column. This binder is shared by all c3 components. -/
theorem quadratic_r0_positive_w_packet_of_neg_weights (t a z : R) (d : ℤ)
    (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP) (q : Fin 6→R)
    (hz : z^4=10*z^2-1) (ho : z^3-9*z=2*a)
    (fit : ∀ i : Fin 6,eval (w i 0) t+a*eval (w i 1) t= -q i) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t
      (quadraticC2FullExpr (quadraticC2TExpr d p) w j))=
      quadraticC2Sum (fun i=>
        (2*q i)*quadraticScaledW t
          (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k)))
          (quadraticC2Pair i).1 (quadraticC2Pair i).2) := by
  rw [quadratic_r0_w_packet_read t a z d p w hz ho]
  simp only [fit,quadraticC2Sum]
  ring

theorem quadratic_w0_c3_strict_circuit_of_neg_weights (t a z : R) (d : ℤ)
    (p : Fin 6→QuadraticTimeTapes) (w : Fin 6→Fin 2→ZP)
    (hz : z^4=10*z^2-1) (ho : z^3-9*z=2*a) (ha : a^2=2)
    (fit : ∀ i : Fin 6,eval (w i 0) t+a*eval (w i 1) t=
      -quadraticR0PairWeight (quadraticR0StrictMatrix t)
        (quadraticW0LeftW t a) (quadraticC2Pair i).1 (quadraticC2Pair i).2) :
    quadraticC2ZRead z (fun j=>IntegerPolyRootReplay.Packing.read t
      (quadraticC2FullExpr (quadraticC2TExpr d p) w j))=
      2*(quadraticScaledColumns t (1+a) (d:R) (quadraticTapeRead t z (p 0))
        (quadraticSharedPairs (d:R) (fun k=>quadraticTapeRead t z (p k))) 3).a := by
  rw [quadratic_r0_positive_w_packet_of_neg_weights t a z d p w _ hz ho fit,
    quadratic_w0_column3_strict_double _ _ _ _ ha,quadratic_c2_contract_pairs]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
