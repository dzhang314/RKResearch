module

public import RKCert.ReviewedNative.SDIRK8VerticalOriginalWords

@[expose] public section

/-! A paid pairing may independently start from the original seed or the
genuine accelerated head on each side. The signed end always starts from
the actual weights when the seed is selected. -/
namespace RKResearch.Certified.Graded.DepthNine.Hybrid
open ShiftedWords ShiftedProbes RearRead DepthEight.Accelerated VerticalNodes
variable {K : Type*} [Field K] {s : ℕ}
open scoped Matrix

inductive Leg (K : Type*) where
  | seed (w : List (Letter K))
  | head (w : List (Letter K))

def Leg.word : Leg K→List (Letter K)
  | .seed w=>w
  | .head w=>w

def Leg.cost : Leg K→ℕ
  | .seed w=>w.length
  | .head w=>2+w.length

def frontSeed (A : Matrix (Fin s) (Fin s) K) (g t : K) : Leg K→Fin s→K
  | .seed _=>1
  | .head _=>high A g t

def rearSeed (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g u : K) : Leg K→Fin s→K
  | .seed _=>b
  | .head _=>low A b g u

def col (A : Matrix (Fin s) (Fin s) K) (g t : K) (e : Leg K) :=
  run A e.word (frontSeed A g t e)

def rowLeg (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g u : K) (e : Leg K) :=
  wordRow A (rearSeed A b g u e) e.word

def value (g t u : K) (w : List (Letter K)) : Leg K→Leg K→K
  | .seed a,.seed z=>model (a++(w++z)) 1
  | .seed a,.head z=>signedOnly g u (a++(w++z))
  | .head a,.seed z=>oneRead g t (a++(w++z))
  | .head a,.head z=>trace g t u (a++(w++z))

private theorem asRun (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (w : List (Letter K)) (v : Fin s→K) :
    reading A b w v=b ⬝ᵥ run A w v := by
  induction w generalizing v with
  | nil=>rfl
  | cons a w ih=>exact ih (act A a v)

variable [CharZero K] {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem actual_value (o : HasOrder 8 A b) (g t u : K) (w : List (Letter K)) (e r : Leg K)
    (pay : e.cost+w.length+r.cost≤7) :
    rowLeg A b g u r ⬝ᵥ run A w (col A g t e)=value g t u w e r := by
  change row (wordRow A (rearSeed A b g u r) r.word) (run A w (run A e.word (frontSeed A g t e)))=_
  rw [wordRow_pair,←read_append_run,←read_append_run]
  cases e with
  | seed a=>
    cases r with
    | seed z=>
      apply reading_one o
      simp only [Leg.cost] at pay
      simp only [Leg.word,List.length_append]
      omega
    | head z=>
      rw [asRun]
      apply signed_only_paid o
      simp only [Leg.cost] at pay
      simp only [Leg.word,List.length_append]
      omega
  | head a=>
    cases r with
    | seed z=>
      apply front_paid o
      simp only [Leg.cost] at pay
      simp only [Leg.word,List.length_append]
      omega
    | head z=>
      rw [asRun]
      apply trace_true o
      simp only [Leg.cost] at pay
      simp only [Leg.word,List.length_append]
      omega

end RKResearch.Certified.Graded.DepthNine.Hybrid
