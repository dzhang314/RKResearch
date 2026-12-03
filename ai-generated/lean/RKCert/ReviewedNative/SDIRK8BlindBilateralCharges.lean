module

public import RKCert.ReviewedNative.SDIRK8BlindPaidBank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bilateral Phases CubicReads FrontRead
open RearRead TwoSiteSquare Square BlindMask FiveCardinal
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

def Cread (g x : K) (k : ℕ) :=
  -(VR g x k+2*VR g x (k+1)-VR g x (k+2))/2
def Yr0 (g x : K) := (Rjet (scalar g) g x).y0/g^2
def Yr1 (g x : K) := (Rjet (scalar g) g x).y1/g^3
abbrev eps (F : Frame A b g) (i : Fin (s+1)) := U F i*Y A b g i
abbrev rho (F : Frame A b g) (i : Fin (s+1)) := lateR F i*Y A b g i

theorem eps_moments (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) (k : ℕ) (hk : k≤1) :
    Cread g (nodes A F.two) k=eps F F.five*rear A g F.five^k+eps F F.four*rear A g F.four^k := by
  have sum:=two_mask_contacts F o w lo nz hd short off k hk
  have clock : (∑ i,b i*U F i*kap (rear A g i)*rear A g i^k)=
      VR g (nodes A F.two) k+2*VR g (nodes A F.two) (k+1)-VR g (nodes A F.two) (k+2):=by
    rw [measured_V F o _ (by omega),measured_V F o _ (by omega),measured_V F o _ (by omega),
      Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [kap,pow_add,pow_one]
    ring
  rw [clock] at sum
  apply (div_eq_iff (by norm_num : (2:K)≠0)).mpr
  linear_combination -sum

theorem rho_sums (F : Frame A b g) (o : HasOrder 8 A b) :
    Yr0 g (nodes A F.two)=∑ i,rho F i ∧
    Yr1 g (nodes A F.two)=∑ i,rear A g i*rho F i := by
  have j:=scaled_four_rear (paid o g) g (nodes A F.two)
  rw [late_exact] at j
  constructor
  · have e:=j.first
    change _=(40320:K)^2*(∑ i,late F i*signedY A b g i) at e
    rw [Yr0,e,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change _=((40320:K)^2*late F i)*(signedY A b g i/g^2)
    rw [div_eq_mul_inv]
    ring
  · have e:=j.second
    change _=(40320:K)^2*(∑ i,rearShift A g i*(late F i*signedY A b g i)) at e
    rw [Yr1,e,div_eq_mul_inv,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change _=(rearShift A g i/g)*(((40320:K)^2*late F i)*(signedY A b g i/g^2))
    simp only [div_eq_mul_inv]
    ring

theorem rho_moments (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    Yr0 g (nodes A F.two)=rho F F.five+rho F F.four ∧
    Yr1 g (nodes A F.two)=rear A g F.five*rho F F.five+rear A g F.four*rho F F.four := by
  have ne : F.five≠F.four:=by
    intro e
    have f:=F.at5.2.1;rw [e,F.at4.2.1] at f;contradiction
  have win:=twin_graph_window o w lo nz hd F.sink F.at6 F.at5.2.1
  have yp : signedY A b g F.p=0:=by change reverseStep A g (reverseStep A g b) F.p=0;rw [win.left,win.at0,mul_zero]
  have yq : signedY A b g F.q=0:=by change reverseStep A g (reverseStep A g b) F.q=0;rw [win.right,win.at0,mul_zero]
  have yt : signedY A b g F.t=0:=win.at0 _
  have off (i) (a : i≠F.five) (d : i≠F.four) : rho F i=0:=by
    by_cases zero : late F i=0
    · change ((40320:K)^2*late F i)*(signedY A b g i/g^2)=0
      rw [zero,mul_zero,zero_mul]
    rcases late_support F (cover_full o w lo nz hd F.D) zero with e|e|e|e|e
    · simp only [e,rho,Y,yt,zero_div,mul_zero]
    · simp only [e,rho,Y,yp,zero_div,mul_zero]
    · simp only [e,rho,Y,yq,zero_div,mul_zero]
    · exact (a e).elim
    · exact (d e).elim
  obtain ⟨v0,v1⟩:=rho_sums F o
  exact ⟨v0.trans (sum_at_two ne off),v1.trans (sum_at_two ne (fun i a d=>mul_eq_zero_of_right _ (off i a d)))⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
