module

public import RKCert.ReviewedNative.SDIRK8SignedSecondCarrier
public import RKCert.ReviewedNative.SDIRK8SignedColumnSeparation

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K} {z u i j : Fin s}

/-- The unit for the signed cross-products is not the ordinary tap
coefficient. The latter may vanish with both carrier weights. -/
theorem signed_scale_unit {g t v d : K} (ng : g≠0) (nt : t≠0) (nv : v≠0)
    (read : v*(4*t*g^2-headBeta g t*(2*g-t))=2*g^2*t*(3*t-2*g)*d) :
    2*g^2*t*(3*t-2*g)≠0 := by
  intro zero
  rw [zero,zero_mul] at read
  have coeff:=(mul_eq_zero.mp read).resolve_left nv
  have forced:=(mul_eq_zero.mp zero).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ng)) nt)
  have atPole : 27*(4*t*g^2-headBeta g t*(2*g-t))=4*g^3:=by
    unfold headBeta
    linear_combination (-9*t^2+30*g*t+29*g^2)*forced
  rw [coeff,mul_zero] at atPole
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ng) atPole.symm

theorem two_receivers_separate (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀k,A k k=g) (term : Sink A z) (next : OnlyTo A z u)
    (Wi : TwoReceivers A g z u i) (Wj : TwoReceivers A g z u j) : i=j := by
  let t:=rearShift A g u
  let N:=edgeMatrix A g
  let vi:=N u i*b u
  let vj:=N u j*b u
  let E:=4*t*g^2-headBeta g t*(2*g-t)
  let R:=2*g^2*t*(3*t-2*g)
  obtain ⟨ri,bi⟩:=Wi.residual o w lo nz hd term next
  obtain ⟨rj,bj⟩:=Wj.residual o w lo nz hd term next
  change vi*E=R*b i at ri
  change vj*E=R*b j at rj
  change N z i*b z+vi=2*t*b i at bi
  change N z j*b z+vj=2*t*b j at bj
  have live:=neighbor_live o w lo g nz hd term next
  have vjn : vj≠0:=mul_ne_zero Wj.feed live.2
  have ru : R≠0:=signed_scale_unit nz live.1 vjn rj
  have mass : vj*b i=vi*b j:=by
    apply mul_left_cancel₀ ru
    linear_combination vi*rj-vj*ri
  have top : vj*N z i=vi*N z j:=by
    apply mul_right_cancel₀ (sink_data o w lo g nz hd term).1
    linear_combination vj*bi-vi*bj+(2*t)*mass
  have clocks := (Wi.clock o w lo nz hd term next).trans (Wj.clock o w lo nz hd term next).symm
  have eq : nodes A i=nodes A j:=by unfold rearShift at clocks;linear_combination -clocks
  apply columns_separate o w lo nz hd vjn eq mass
  intro k
  by_cases zc : k=z
  · subst k
    exact top
  by_cases uc : k=u
  · subst k
    dsimp only [vi,vj,N]
    ring
  have zero {l : Fin s} (W : TwoReceivers A g z u l) : edgeMatrix A g k l=0:=by
    by_contra hit
    exact (W.only k hit).elim zc uc
  rw [zero Wi,zero Wj,mul_zero,mul_zero]

end RKResearch.Certified.Graded.RearRead
