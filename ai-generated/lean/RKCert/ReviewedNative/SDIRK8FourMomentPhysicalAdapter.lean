module

public import RKCert.ReviewedNative.GradedFourMomentElimination
public import RKCert.ReviewedNative.SDIRK8BothFiveContactSites
public import RKCert.ReviewedNative.SDIRK8PhysicalDonorFits
public import RKCert.ReviewedNative.BushyMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
open GradedPathHeight ShiftedWords Bilateral CubicReads FrontRead RearRead Phases Square
open QuadraticPackedRead
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}
open MomentWindow

structure Evidence (K : Type*) where
  P : MomentWindow.Bank K
  M : FourRows K
  front : Score K
  rear : Score K
  U : Triple K
  V : Triple K

def FileValid (g x y B R : K) (d : Evidence K) : Prop:=
  let f:=actual false g x y
  let r:=actual true g x y
  SideFit d.P false f.T g B f.h f.j d.front ∧
  SideFit d.P true r.T g R r.h r.j d.rear ∧
  Calibrated d.P d.M ∧ Bezout (coeffMinor d.M 2) (coeffMinor d.M 3) d.U d.V

/-- These are precisely four finite scalar-algebra cases. No original
tableau variable or graph data is quantified inside the certificate. -/
def CasePaid (k : Case) (zeroRear : Bool) (g z : K) : Prop:=
  ∃ d : Evidence K,FileValid g (val (X k) g z) (val (Y k) g z)
    (val (survivor k false) g z) (if zeroRear then 0 else val (survivor k true) g z) d

theorem physical_four_contradiction (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {B : K} (S : Scale A g B) (D : Evidence K)
    (ok : FileValid g (nodes A F.two) (nodes A F.five) B (upperBeta F) D) : False := by
  obtain ⟨sf,sr,matrix,bez⟩:=ok
  let f:=atSlot F.z F.u F.v F.two F.three
  let r:=atSlot F.t F.p F.q F.five F.four
  have all:=cover_full o w lo nz hd F.D
  have term:=top_sink F.D all F.sink.2.1
  obtain ⟨a,line⟩:=weighted_quadratic_line o w lo nz hd term
  have f3 : (3*(nodes A F.two-g))/2=shift A g F.three:=by
    apply (div_eq_iff (by norm_num : (2:K)≠0)).mpr
    change 3*(nodes A F.two-g)=(nodes A F.three-g*1)*2
    linear_combination -F.ordinary
  have r4 : (3*(1-g-nodes A F.five))/2=rearShift A g F.four:=by
    apply (div_eq_iff (by norm_num : (2:K)≠0)).mpr
    change 3*(1-g-nodes A F.five)=(1-g-nodes A F.four)*2
    linear_combination -(F.reflected o w lo nz hd)
  change SideFit D.P false (Fjet (scalar g) g (nodes A F.five)) g B
    (nodes A F.two-g) (3*(nodes A F.two-g)/2) D.front at sf
  change SideFit D.P true (Rjet (scalar g) g (nodes A F.two)) g (upperBeta F)
    (rearShift A g F.five) (3*(1-g-nodes A F.five)/2) D.rear at sr
  rw [f3,←show shift A g F.two=nodes A F.two-g by change nodes A F.two-g*1=_;ring] at sf
  rw [r4] at sr
  apply eliminate (f:=f) (r:=r) (c:=nodes A) (a:=a) (ordinary_contacts F o w lo nz hd short S)
    (signed_contacts F o w lo nz hd) _ _ sf sr _ line _ _ matrix bez
  · intro i
    change g+(nodes A i-g*1)=nodes A i
    ring
  · intro i
    change 1-g-(1-g-nodes A i)=nodes A i
    ring
  · intro i
    rcases frame_sites F (all i) with h|h|h|h|h|h|h|h|h|h
    · exact Or.inl ⟨.origin,h⟩
    · exact Or.inl ⟨.left,h⟩
    · exact Or.inl ⟨.right,h⟩
    · exact Or.inl ⟨.first,h⟩
    · exact Or.inl ⟨.second,h⟩
    · exact Or.inr ⟨.second,h⟩
    · exact Or.inr ⟨.first,h⟩
    · exact Or.inr ⟨.left,h⟩
    · exact Or.inr ⟨.right,h⟩
    · exact Or.inr ⟨.origin,h⟩
  · intro k h
    exact o.bushy_moment_div k (by omega)
  · intro k h
    exact o.monomialStageDefect_moment 1 k (by omega)

theorem undetected_of_four_files (check : ∀ (k : Case) (r : Bool) (g z : K),Point k g z→CasePaid k r g z)
    (o : HasOrder 8 A b) (w : s+1≤10) (lo : A.IsLowerTriangular) (g : K) (nz : g≠0) (hd : ∀ i,A i i=g)
    (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i) : ∀ i,b i*D2 A i=0 := by
  by_contra h
  obtain ⟨F,k,z,B,p,x,y,S,_,_,_,seen,_⟩:=physical_donor_specialization o w lo g nz hd short
  obtain ⟨head,back⟩:=seen h
  rcases back with l|r
  · obtain ⟨D,ok⟩:=check k true g z p
    exact physical_four_contradiction F o w lo nz hd short S D
      (by simpa only [x,y,←head,ite_true,l] using ok)
  · obtain ⟨D,ok⟩:=check k false g z p
    exact physical_four_contradiction F o w lo nz hd short S D
      (by simpa only [x,y,←head,Bool.false_eq_true,ite_false,←r] using ok)

end RKResearch.Certified.Graded.IntegralWord.Delayed.DonorChart
