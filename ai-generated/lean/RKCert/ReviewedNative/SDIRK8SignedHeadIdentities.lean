module

public import RKCert.ReviewedNative.SDIRK8SignedPhysicalCubic
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem actual_first_signed (o : HasOrder 8 A b) (width : s≤10)
    (low : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) :
    reverseStep A g b=reverseMark A g b := by
  ext i
  have rr:=congrFun (first_row_law o width low (fun q=>(hd q).trans_ne nz)) i
  change 1*((b ᵥ* A) i-0*b i)+(1*(nodes A i*b i-1*b i)+0)=0 at rr
  rw [step_at,mark_at]
  linear_combination rr

def headBeta (g t : K) : K := g^2+2*g*t-t^2

omit [CharZero K] in
theorem second_at_neighbor (o : HasOrder 8 A b) (width : s≤10)
    (low : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    {t j : Fin s} (term : Sink A t) (one : OnlyTo A t j) :
    signedSecond A b j=headBeta g (1-g-nodes A j)*b j := by
  have t0:=(sink_data o width low g nz hd term).2
  have bal:=neighbor_balance o width low g nz hd one
  change 2*(reverseStep A 0 (reverseMark A 0 b) j)-reverseMark A 0 (reverseMark A 0 b) j=_
  simp only [step_at,out_read one g (hd _),mark_at,t0,headBeta]
  linear_combination (2*g)*bal

/-- At any sole original neighbor of the true sink the same actual
signed quadratic defect identity holds through all physical rows.
This version does not divide by its weight, its shift or the diagonal. -/
theorem actual_signed_beta (o : HasOrder 8 A b) (width : s≤10)
    (low : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    {t j : Fin s} (term : Sink A t) (one : OnlyTo A t j) :
    g^2 • reverseMark A g (signedSecond A b)=
      headBeta g (1-g-nodes A j) • reverseStep A g (signedSecond A b) := by
  let q:=signedSecond A b
  let M:=reverseStep A g
  let H:=reverseMark A g
  let beta:=headBeta g (1-g-nodes A j)
  have q5 : q∈silentRows A 5:=by rw [show q=combination A b (secondTerms K) from (second_combo A b).symm]; exact (term_membership o).2.1
  obtain ⟨q4,m4,_⟩:=shifted_paid o g
  have hm:=adjAct_silent (.mark (1-g)) q5
  rw [adj_mark_shift,Submodule.neg_mem_iff] at hm
  have qt : q t=g^2*b t:=second_at_sink term g (hd _) (sink_data o width low g nz hd term).2
  have qj : q j=beta*b j:=second_at_neighbor o width low g nz hd term one
  have m0 : M q t=0:=strict_at_sink term g (hd _) _
  have m1 : M q j=A t j*q t:=strict_at_neighbor one g (hd _) _
  have live:=mul_ne_zero (pow_ne_zero 2 nz) (sink_data o width low g nz hd term).1
  have actual : g^2 • H q-beta • M q=0 := by
    apply zero_from_two_reads (rank_eight_silent o width low (fun i=>(hd i).trans_ne nz)).2.2.1
      q4 m4 ((silentRows A 4).sub_mem ((silentRows A 4).smul_mem _ hm) ((silentRows A 4).smul_mem _ m4))
      (qt.trans_ne live) m0 (m1.trans_ne (mul_ne_zero one.2.1 (qt.trans_ne live)))
    · change g^2*((1-g-nodes A t)*q t)-beta*M q t=0
      rw [(sink_data o width low g nz hd term).2,sub_self,m0]
      ring
    · change g^2*((1-g-nodes A j)*q j)-beta*M q j=0
      rw [qj,m1,qt]
      linear_combination -(beta*g^2)*(neighbor_balance o width low g nz hd one)
  exact sub_eq_zero.mp actual

end RKResearch.Certified.Graded.RearRead
