module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationScalar
public import RKCert.ReviewedNative.SDIRK8FrontNormSpecialization
public import RKCert.ReviewedNative.SDIRK8LegendreSignedDefects
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
open RKResearch RegularClock RegularClock.FrontClock GradedPathHeight
open CubicReads RearRead DelayedRatio Opening Interpolation SmallProjectiveCubicCut ShiftedWords
open scoped Matrix

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

def reverseClockBi (r : Bi R) : Bi R := ⟨r.zz,r.zx,r.xz,r.xx⟩

theorem reverseClockBi_read (r : Bi R) (a d : R) :
    (reverseClockBi r).eval ⟨d,1⟩ ⟨a,1⟩=r.eval ⟨a,1⟩ ⟨d,1⟩ := by
  unfold reverseClockBi Bi.eval
  ring

/-- The literal raw clock polynomial in either fourth-stage variable.
No symmetry of the two marked-word rows, degree drop, or cofactor
factorisation is presumed in this definition. -/
def rawFourthClockRow (reverse : Bool) (g u v x : R) : R :=
  let r := integralRows g u v 0
  let t := integralRows g u v 1
  let r' := match reverse with | false => r | true => reverseClockBi r
  let t' := match reverse with | false => t | true => reverseClockBi t
  FrontClock.constant r' t'+FrontClock.linear g r' t'*x+FrontClock.square g r' t'*x^2

theorem map_rawFourthClockRow (φ : R→+*S) (rev : Bool) (g u v x : R) :
    φ (rawFourthClockRow rev g u v x)=rawFourthClockRow rev (φ g) (φ u) (φ v) (φ x) := by
  cases rev <;> simp only [rawFourthClockRow,reverseClockBi,
    ←map_rows φ g u v 0,←map_rows φ g u v 1,mapBi,FrontClock.constant,FrontClock.linear,
    FrontClock.square,map_pow,map_mul,map_sub,map_add]

end Ring

private theorem walk_at_spine_index
    {I R : Type*} [Zero R] {M : Matrix I I R} {b : I→R} {H : ℕ}
    (P : FullSpine M b H) (n : ℕ) (i : Fin (H+1)) (size : i.val+n=H) :
    Steps M b n (P.node i) := by
  induction n generalizing i with
  | zero =>
    have last : i=Fin.last H := Fin.ext (by simpa using size)
    subst i
    exact P.terminal
  | succ n ih =>
    let k : Fin H := ⟨i.val,by omega⟩
    have equal : k.castSucc=i := Fin.ext rfl
    have next : k.succ.val+n=H := by dsimp [k]; omega
    refine ⟨P.node k.succ,?_,ih k.succ next⟩
    simpa only [equal] using P.edge k

section Actual
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_forward_clock_row (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) :
    rawFourthClockRow false g (F.t/g) (F.u/g) (nodes A (F.spine.node 3)/g)=0 :=
  RegularClock.FrontClock.original F o lo ng hd

theorem actual_reverse_clock_row (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) :
    rawFourthClockRow true g (F.t/g) (F.u/g) ((1-nodes A (F.spine.node 6))/g)=0 := by
  let r:=integralRows g (F.t/g) (F.u/g) 0
  let t:=integralRows g (F.t/g) (F.u/g) 1
  let a:=nodes A (F.spine.node 3)
  let d:=1-nodes A (F.spine.node 6)
  have gd : g*(d/g)=d := by field_simp [ng]
  change FrontClock.constant (reverseClockBi r) (reverseClockBi t)+
    FrontClock.linear g (reverseClockBi r) (reverseClockBi t)*(d/g)+
    FrontClock.square g (reverseClockBi r) (reverseClockBi t)*(d/g)^2=0
  apply FrontClock.necessary g (d/g) a
  · rw [gd,reverseClockBi_read]
    exact paid_integral_rows F o lo ng hd 0
  · rw [gd,reverseClockBi_read]
    exact paid_integral_rows F o lo ng hd 1

private structure PoleGuards (v : K) : Prop where
  one : v-1≠0
  two : v-2≠0
  beta : B v≠0
  feed : DelayedRatio.feed v≠0

private theorem original_pole_guards (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (dirty : ∀ i,monomialStageDefect A 1 i≠0) :
    PoleGuards (F.t/g) ∧ PoleGuards (F.u/g) := by
  let e := F.ends o lo ng hd
  have walk : ∃ j,Steps (edgeMatrix A g) b 9 j :=
    ⟨F.spine.node 0,walk_at_spine_index F.spine 9 0 (by decide)⟩
  obtain ⟨a,b₀,c,d⟩:=Hybrid.PaidSextic.no_vertical_end_on_nine_edges o F.width.le lo ng hd walk F
  have off (x r : K) (hx : x≠r*g) : x/g-r≠0 := by
    intro zero
    exact hx ((div_eq_iff ng).mp (sub_eq_zero.mp zero))
  obtain ⟨kf,front⟩ := forward_defects F o lo ng hd e
  obtain ⟨kr,_,lam,_,_,rear⟩ := reverse_defects F o lo ng hd e (dirty _)
  have bf : B (F.t/g)≠0 := by
    intro bz
    have row := front (1:Fin 3)
    change normalizedDefect A g _=B (F.t/g) at row
    rw [bz] at row
    exact div_ne_zero (dirty _) (pow_ne_zero _ ng) row
  have br : B (F.u/g)≠0 := by
    intro bz
    have row := rear (1:Fin 3)
    change normalizedDefect A g _=lam*B (F.u/g) at row
    rw [bz,mul_zero] at row
    exact div_ne_zero (dirty _) (pow_ne_zero _ ng) row
  exact ⟨⟨off F.t 1 (by simpa only [one_mul] using a),off F.t 2 c,bf,kf⟩,
    ⟨off F.u 1 (by simpa only [one_mul] using b₀),off F.u 2 d,br,kr⟩⟩

/-- An occupied forward fourth clock pays both its nonconstant pole
factor and the literal raw clock equation. No weight is divided. -/
theorem original_front_occupation (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (dirty : ∀ i,monomialStageDefect A 1 i≠0)
    (j : Fin 3) (ho : nodes A (F.spine.node 3)=nodes A (RKResearch.Certified.Graded.DepthNine.Legendre.site F.spine.node j)) :
    openingPole (F.t/g) j=0 ∧
      rawFourthClockRow false g (F.t/g) (F.u/g) (1+(j.val:K)*(F.t/g))=0 := by
  have p := (original_pole_guards F o lo ng hd dirty).1
  have eq := (original_clocks F o lo ng hd (F.ends o lo ng hd) j).1
  have h : shift A g (F.spine.node 3)/g=(j.val:K)*(F.t/g) := by
    change (nodes A (F.spine.node 3)-g*1)/g=_
    rw [ho,eq]
    change (g+(j.val:K)*(g*(F.t/g))-g*1)/g=_
    apply (div_eq_iff ng).mpr
    ring
  have x : nodes A (F.spine.node 3)/g=1+(j.val:K)*(F.t/g) := by
    rw [ho,eq]
    change (g+(j.val:K)*(g*(F.t/g)))/g=_
    apply (div_eq_iff ng).mpr
    ring
  obtain ⟨read,live⟩:=original_front F o lo ng hd
  refine ⟨openingPole_zero j p.one p.two p.beta p.feed (den_eq_zero_of_early_shift read p.beta live h),?_⟩
  rw [←x]
  exact actual_forward_clock_row F o lo ng hd

/-- The same result at the original signed-reverse fourth clock.
The strict action's terminal path, not a normalized signed weight,
pays the pole. -/
theorem original_reverse_occupation (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀ i,A i i=g) (dirty : ∀ i,monomialStageDefect A 1 i≠0)
    (j : Fin 3) (ho : nodes A (F.spine.node 6)=nodes A (RKResearch.Certified.Graded.DepthNine.Legendre.site F.rearSites j)) :
    openingPole (F.u/g) j=0 ∧
      rawFourthClockRow true g (F.t/g) (F.u/g) (1+(j.val:K)*(F.u/g))=0 := by
  have p := (original_pole_guards F o lo ng hd dirty).2
  have eq := (original_clocks F o lo ng hd (F.ends o lo ng hd) j).2
  have h : rearShift A g (F.spine.node 6)/g=(j.val:K)*(F.u/g) := by
    change (1-g-nodes A (F.spine.node 6))/g=_
    rw [ho,eq]
    change (1-g-(1-(g+(j.val:K)*(g*(F.u/g)))))/g=_
    apply (div_eq_iff ng).mpr
    ring
  have x : (1-nodes A (F.spine.node 6))/g=1+(j.val:K)*(F.u/g) := by
    rw [ho,eq]
    change (1-(1-(g+(j.val:K)*(g*(F.u/g)))))/g=_
    apply (div_eq_iff ng).mpr
    ring
  obtain ⟨read,live⟩:=original_rear F o lo ng hd
  refine ⟨openingPole_zero j p.one p.two p.beta p.feed (den_eq_zero_of_early_shift read p.beta live h),?_⟩
  rw [←x]
  exact actual_reverse_clock_row F o lo ng hd

end Actual
end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive
