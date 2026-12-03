module

public import RKCert.ReviewedNative.SDIRK8BlindMaskReads
public import RKCert.ReviewedNative.SDIRK8BothFiveContactSites
public import RKCert.ReviewedNative.SDIRK8PhysicalBlindSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bilateral Phases CubicReads FrontRead
open RearRead TwoSiteSquare Square BlindMask
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

/-- Quartic mask in the true dimensionless head shift. -/
abbrev U (F : Frame A b g) := mask A g (head A g F.two) (head A g F.three)

omit [CharZero K] in
theorem front_mask_zero (F : Frame A b g) (nz : g≠0) (B : BlindHead F) :
    U F F.u=0 ∧ U F F.v=0 ∧ U F F.two=0 ∧ U F F.three=0 := by
  have zero {i} (d : donorP g (shift A g i)=0) : head A g i^2-2*head A g i-1=0:=by
    change (nodes A i-g*1)^2-2*g*(nodes A i-g*1)-g^2=0 at d
    simp only [mul_one] at d
    unfold head
    field_simp [nz]
    linear_combination d
  simp only [U,mask,zero B.donor1,zero B.donor2,zero_mul,sub_self,mul_zero,and_self]

/-- The exchanged normalized shift belongs to the other *actual*
donor.  No assertion is made that a donor avoids the two interior
fixed clocks. -/
theorem true_rear_pair (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    rear A g F.q=2-rear A g F.p ∧ rear A g F.q≠rear A g F.p ∧
    rear A g F.p≠0 ∧ rear A g F.q≠0 ∧ rear A g F.t=0 := by
  have all:=cover_full o w lo nz hd F.D
  have term:=top_sink F.D all F.sink.2.1
  have lp:=before_top_only o w lo nz hd F.D all F.sink F.at6.left.2
  have lq:=before_top_only o w lo nz hd F.D all F.sink F.at6.right.2
  have clocks:=neighbor_clocks o w lo g nz hd term lp lq F.at6.ne
  have dist : rearShift A g F.p≠rearShift A g F.q:=by
    intro e
    apply clocks
    unfold rearShift at e
    linear_combination -e
  obtain ⟨sink,p,q⟩:=signed_donors F o w lo nz hd
  have prod : (rearShift A g F.p-rearShift A g F.q)*(rearShift A g F.q+rearShift A g F.p-2*g)=0:=by
    unfold donor at p q
    linear_combination p-q
  have eq:=(mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr dist)
  change rearShift A g F.q/g=2-rearShift A g F.p/g ∧
    rearShift A g F.q/g≠rearShift A g F.p/g ∧ rearShift A g F.p/g≠0 ∧
    rearShift A g F.q/g≠0 ∧ rearShift A g F.t/g=0
  refine ⟨?_,fun e=>dist.symm ((div_left_inj₀ nz).mp e),
    div_ne_zero (neighbor_live o w lo g nz hd term lp).1 nz,
    div_ne_zero (neighbor_live o w lo g nz hd term lq).1 nz,by rw [sink,zero_div]⟩
  field_simp [nz]
  linear_combination eq

theorem source_Y_zero (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) : b F.z=0 ∧ signedY A b g F.z=0 := by
  obtain ⟨_,bz,_,silent⟩:=original_source_only F o w lo nz hd short off
  exact ⟨bz,silent _ (clean_step g (clean_step g (clean_seed o (by decide : 4+1≤8))))⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
