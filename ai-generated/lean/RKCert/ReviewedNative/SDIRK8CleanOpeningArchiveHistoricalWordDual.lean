module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Suffix
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

@[expose] public section

/-! The historical left fold updates a front divided-monomial
polynomial. Its transpose is the stock backward terminal read on
factorial moments. Only linear operators enter this bridge. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial SmallProjectiveCubicCut IntegralWord ArchiveQ0

variable {R : Type*} [CommRing R]

def historicalRise : Option (Pair R)→ℕ→R
  | none,_=>1
  | some p,j=>((j+1:ℕ):R)*p.z

def historicalFall (g : R) : Option (Pair R)→R
  | none=>g
  | some p=>p.x

noncomputable def historicalShift (f : ℕ→R) : R[X] →ₗ[R] R[X] :=
  Polynomial.lsum fun j => (monomial (j+1)) ∘ₗ LinearMap.mulLeft R (f j)

noncomputable def historicalAction (g : R) (o : Option (Pair R)) : R[X] →ₗ[R] R[X] :=
  historicalShift (historicalRise o)-historicalFall g o • LinearMap.id

noncomputable def historicalMomentEval (m : ℕ→R) : R[X] →ₗ[R] R :=
  Polynomial.lsum fun j=>LinearMap.mulLeft R (m j)

private theorem historical_shift_monomial (f : ℕ→R) (j : ℕ) (c : R) :
    historicalShift f (monomial j c)=monomial (j+1) (f j*c) := by
  simp [historicalShift,Polynomial.lsum_apply]

private theorem historical_shift_coeff_zero (f : ℕ→R) (p : R[X]) :
    (historicalShift f p).coeff 0=0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,coeff_add,hp,hq,add_zero]
  | monomial j c=>simp only [historical_shift_monomial,coeff_monomial_succ]

private theorem historical_shift_coeff_succ (f : ℕ→R) (p : R[X]) (j : ℕ) :
    (historicalShift f p).coeff (j+1)=f j*p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,coeff_add,hp,hq,mul_add]
  | monomial k c=>
    rw [historical_shift_monomial]
    by_cases hk : k=j
    · subst k
      simp only [coeff_monomial_same]
    · have hs : j+1≠k+1 := by omega
      rw [coeff_monomial_of_ne _ hs,coeff_monomial_of_ne _ (Ne.symm hk),mul_zero]

/-- The historical first slot has no predecessor. -/
theorem historical_action_coeff_zero (g : R) (o : Option (Pair R)) (p : R[X]) :
    (historicalAction g o p).coeff 0= -(historicalFall g o*p.coeff 0) := by
  change (historicalShift (historicalRise o) p-historicalFall g o • p).coeff 0=_
  simp only [coeff_sub,historical_shift_coeff_zero,Polynomial.coeff_smul,smul_eq_mul,zero_sub]

/-- The historical mark has coefficient (j+1)z times the previous
slot minus x times the current slot; a strict hop has z=1 without
the index factor and subtracts g times the current slot. -/
theorem historical_action_coeff_succ (g : R) (o : Option (Pair R)) (p : R[X]) (j : ℕ) :
    (historicalAction g o p).coeff (j+1)=
      historicalRise o j*p.coeff j-historicalFall g o*p.coeff (j+1) := by
  change (historicalShift (historicalRise o) p-historicalFall g o • p).coeff (j+1)=_
  simp only [coeff_sub,historical_shift_coeff_succ,Polynomial.coeff_smul,smul_eq_mul]

theorem historical_moment_eval_monomial (m : ℕ→R) (j : ℕ) (c : R) :
    historicalMomentEval m (monomial j c)=c*m j := by
  simp [historicalMomentEval,Polynomial.lsum_apply,mul_comm]

theorem historical_action_dual (g : R) (o : Option (Pair R)) (m : ℕ→R) (p : R[X]) :
    historicalMomentEval m (historicalAction g o p)=
      historicalMomentEval (readTerminal g [o] m) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,hp,hq]
  | monomial j c=>
    change historicalMomentEval m
      (historicalShift (historicalRise o) (monomial j c)-
        historicalFall g o • monomial j c)=_
    simp only [historical_shift_monomial,map_sub,map_smul,historical_moment_eval_monomial]
    cases o <;> simp [historicalRise,historicalFall,readTerminal,smul_eq_mul] <;> ring

noncomputable def historicalApply (g : R) (w : List (Option (Pair R))) (p : R[X]) : R[X] :=
  w.foldl (fun a o=>historicalAction g o a) p

theorem historical_fold_dual (g : R) (w : List (Option (Pair R))) (m : ℕ→R) (p : R[X]) :
    historicalMomentEval m (historicalApply g w p)=
      historicalMomentEval (readTerminal g w m) p := by
  induction w generalizing p with
  | nil=>rfl
  | cons o w ih=>
    have step : readTerminal g [o] (readTerminal g w m)=readTerminal g (o::w) m := by
      funext j
      cases o <;> rfl
    change historicalMomentEval m (historicalApply g w (historicalAction g o p))=_
    rw [ih,historical_action_dual,step]

private theorem historical_signed_terminal_read (g v : R) (w : List (Option (Pair R))) (j : ℕ)
    (budget : j+w.length≤5) :
    readTerminal g w (moment (rearHead g v)) j=signedArchiveFlow g v w j := by
  induction w generalizing j with
  | nil=>
    have bj : j+2≤7 := by
      simp only [List.length_nil,Nat.add_zero] at budget
      omega
    rw [signed_archive_head_basis g v j bj]
    simp [readTerminal,moment,dotFour,rearHead,a0,a1,a2,basisMoment,Nat.add_assoc,sub_eq_add_neg]
  | cons o w ih=>
    have h0:=ih j (by simp only [List.length_cons] at budget;omega)
    have h1:=ih (j+1) (by simp only [List.length_cons] at budget;omega)
    cases o
    · simp only [readTerminal,h0,h1,Moment.signed_prefix_hop]
    · simp only [readTerminal,h0,h1,Moment.signed_prefix_mark]

noncomputable def historicalFrontWord (g : R) (w : List (Option (Pair R))) : R[X] :=
  historicalApply g w (monomial 0 (1:R))

/-- Start the historical front fold at one and pair with the
signed rear head. The terminal index budget is preserved. -/
theorem historical_front_word_read (g v : R) (w : List (Option (Pair R))) (budget : w.length≤5) :
    historicalMomentEval (moment (rearHead g v)) (historicalFrontWord g w)=
      signedArchiveFlow g v w 0 := by
  rw [historicalFrontWord,historical_fold_dual,historical_moment_eval_monomial,one_mul]
  exact historical_signed_terminal_read g v w 0 (by simpa using budget)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
