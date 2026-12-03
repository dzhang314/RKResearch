module

public import RKCert.ReviewedNative.GradedShiftedWordMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
/-! A scalar word and its time-reflected transpose have exactly the
same cost. The proof is algebraic: on x^i and (1−x)^j use the rational
beta pairing. No reversed tableau, quadrature rule or weight division. -/
namespace RKResearch.Certified.Graded.ShiftedWords.Mirror
variable {K : Type*} [Field K] [CharZero K]

def beta (K : Type*) [Field K] (i j : ℕ) : K :=
  (i.factorial:K)*(j.factorial:K)/((i+j+1).factorial:K)

private theorem fac_live (n : ℕ) : (n.factorial:K)≠0 := by exact_mod_cast Nat.factorial_ne_zero n

theorem beta_zero (i : ℕ) : beta K i 0=1/((i+1:ℕ):K) := by
  have h : ((i:K)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero i
  simp only [beta,Nat.add_zero,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add]
  field_simp [fac_live (K:=K) i,h]

omit [CharZero K] in
theorem beta_symm (i j : ℕ) : beta K i j=beta K j i := by
  simp only [beta,Nat.add_comm j i,mul_comm]

theorem beta_succ (i j : ℕ) :
    beta K (i+1) j=((i+1:ℕ):K)*beta K i j/((i+j+2:ℕ):K) := by
  have e : i+1+j+1=(i+j+1)+1:=by omega
  have h : ((i+j+2:ℕ):K)≠0:=by exact_mod_cast (by omega : i+j+2≠0)
  change _=((i+1:ℕ):K)*beta K i j/((i+j+1+1:ℕ):K)
  simp only [beta,e,Nat.factorial_succ,Nat.cast_mul]
  field_simp [fac_live (K:=K) (i+j+1),h]

theorem beta_hop (i j : ℕ) :
    beta K (i+1) j/((i+1:ℕ):K)=beta K i (j+1)/((j+1:ℕ):K) := by
  rw [beta_succ,beta_symm i (j+1),beta_succ,beta_symm j i,Nat.add_comm j i]
  have a : ((i+1:ℕ):K)≠0:=by exact_mod_cast Nat.succ_ne_zero i
  have b : ((j+1:ℕ):K)≠0:=by exact_mod_cast Nat.succ_ne_zero j
  field_simp [a,b]

theorem beta_mark (i j : ℕ) :
    beta K (i+1) j+beta K i (j+1)=beta K i j := by
  rw [beta_succ,beta_symm i (j+1),beta_succ,beta_symm j i,Nat.add_comm j i]
  have h : ((i+j+2:ℕ):K)≠0:=by exact_mod_cast (by omega : i+j+2≠0)
  field_simp [h]
  push_cast
  ring

end RKResearch.Certified.Graded.ShiftedWords.Mirror
