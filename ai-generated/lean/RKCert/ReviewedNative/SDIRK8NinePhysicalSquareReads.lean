module

public import RKCert.ReviewedNative.MarkedNineAffineFit
public import RKCert.ReviewedNative.SDIRK8NineOriginalPooled
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Use the literal opening read on each early singleton. For the signed
orientation the equality is weighted from the outset; it is not divided by
the output weight. At the repeated site no square or known mark is assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.OriginalMarkFit
open DelayedRatio MarkedQuadrature MarkedQuadrature.NineFit
variable {K : Type*} [Field K]

def opening (b q : Fin 10→K) (g t : K) : Prop :=
  ∀j : Fin 4,let i : Fin 10:=⟨j.val,by omega⟩
    b i*q i=Factor g t j.val*b i

def earlyFactor (g t : K) (i : Fin 9) := Factor g t i.val

theorem original_forward {s : ℕ} {p : Fin 10→Fin s} {b q : Fin s→K} {g t : K}
    (read : Frame.FourReads p q 1 g t) : opening (b ∘ p) (q ∘ p) g t := by
  obtain ⟨e0,e1,e2,e3⟩:=read
  intro j
  fin_cases j
  · change b (p 0)*q (p 0)=Factor g t 0*b (p 0)
    have e : q (p 0)=Factor g t 0:=by simpa only [Pi.one_apply,mul_one] using e0
    rw [e,mul_comm]
  · change b (p 1)*q (p 1)=Factor g t 1*b (p 1)
    have e : q (p 1)=Factor g t 1:=by simpa only [Pi.one_apply,mul_one] using e1
    rw [e,mul_comm]
  · change b (p 2)*q (p 2)=Factor g t 2*b (p 2)
    have e : q (p 2)=Factor g t 2:=by simpa only [Pi.one_apply,mul_one] using e2
    rw [e,mul_comm]
  · change b (p 3)*q (p 3)=Factor g t 3*b (p 3)
    have e : q (p 3)=Factor g t 3:=by simpa only [Pi.one_apply,mul_one] using e3
    rw [e,mul_comm]

theorem original_signed {s : ℕ} {p : Fin 10→Fin s} {b q : Fin s→K} {g t : K}
    (read : Frame.FourReads p (b*q) b g t) : opening (b ∘ p) (q ∘ p) g t := by
  obtain ⟨e0,e1,e2,e3⟩:=read
  intro j
  fin_cases j
  · exact e0
  · exact e1
  · exact e2
  · exact e3

structure SquareInput (a : Fin 9) (c e : Fin 9→K) (w h v : Fin 9→K) : Prop where
  pay : Merged w h v c
  marked : ∀i,i≠a→i∉late→h i=e i*w i
  squared : ∀i,i≠a→i∉late→v i=e i^2*w i
  singleton : ∀i∈late,w i*v i=h i^2

theorem pool_reads {a : Fin 9} {b c q : Fin 10→K} {g t : K}
    (openings : opening b q g t) (safe : a∉late) (pay : PoolAt a b c q) :
    SquareInput a (c ∘ (4:Fin 10).succAbove) (earlyFactor g t)
      (mergeCoefficient 4 a b) (mergeCoefficient 4 a (b*q)) (mergeCoefficient 4 a (b*(q*q))) := by
  have early (i : Fin 9) (out : i∉late) :
      b ((4:Fin 10).succAbove i)*q ((4:Fin 10).succAbove i)=earlyFactor g t i*b ((4:Fin 10).succAbove i):=by
    have lim : ∀j : Fin 9,j∉late→j.val<4:=by decide
    have lt:=lim i out
    rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc<(4:Fin 10) from lt)]
    exact openings ⟨i.val,lt⟩
  refine ⟨pay,?_,?_,?_⟩
  · intro i ne out
    simpa only [mergeCoefficient,ite_eq_right ne,add_zero,Pi.mul_apply] using early i out
  · intro i ne out
    simp only [mergeCoefficient,ite_eq_right ne,add_zero,Pi.mul_apply]
    apply singleton_known
    exact (early i out).trans (mul_comm _ _)
  · intro i inside
    exact singleton_square _ _ _ _ _ (fun e=>safe (e ▸ inside))

end RKResearch.Certified.Graded.DepthNine.OriginalMarkFit
