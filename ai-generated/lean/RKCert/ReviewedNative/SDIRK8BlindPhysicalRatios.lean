module

public import RKCert.ReviewedNative.SDIRK8BlindProductFile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bilateral Phases CubicReads FrontRead
open RearRead Square BlindMask FiveCardinal MomentWindow
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

theorem true_Z (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) :
    Zrear g (nodes A F.five)=rear A g F.four := by
  unfold Zrear Xrear rear
  field_simp [nz]
  linear_combination -F.reflected o w lo nz hd

theorem true_U (F : Frame A b g) (nz : g≠0) (i : Fin (s+1)) :
    donorU g (nodes A F.two) (rear A g i)=U F i := by
  unfold donorU
  rw [absolute_third F]
  have e : 1-g-g*rear A g i=nodes A i:=by unfold rear;field_simp [nz];ring
  rw [e]
  rfl

theorem actual_ratios (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) {L : ProductFile K} (ok : FileValid L g (nodes A F.two) (nodes A F.five)) :
    nu F .first=L.ratio .first*mu F .first ∧ nu F .second=L.ratio .second*mu F .second := by
  let X:=Xrear g (nodes A F.five)
  let Z:=Zrear g (nodes A F.five)
  have xx : X=rear A g F.five:=rfl
  have zz : Z=rear A g F.four:=true_Z F o w lo nz hd
  have rr:=rho_moments F o w lo nz hd
  have rx : X*rho F F.five+Z*rho F F.four=X*L.r5+Z*L.r4:=by
    exact (show X*rho F F.five+Z*rho F F.four=Yr1 g (nodes A F.two) by rw [xx,zz];exact rr.2.symm).trans ok.r1
  obtain ⟨r5,r4⟩:=pair_unique ok.separate (rr.1.symm.trans ok.r0) rx
  have e0:=eps_moments F o w lo nz hd short off 0 (by decide)
  have e1:=eps_moments F o w lo nz hd short off 1 (by decide)
  have ex0 : eps F F.five+eps F F.four=L.e5+L.e4:=by
    simpa only [pow_zero,mul_one] using e0.symm.trans ok.c0
  have ex1 : X*eps F F.five+Z*eps F F.four=X*L.e5+Z*L.e4:=by
    calc
      _ = Cread g (nodes A F.two) 1:=by rw [xx,zz];simpa only [pow_one,mul_comm] using e1.symm
      _ = _:=ok.c1
  obtain ⟨e5,e4⟩:=pair_unique ok.separate ex0 ex1
  have rel (i) : rho F i*(b i*U F i)=eps F i*(b i*lateR F i):=by unfold rho eps;ring
  have a:=rel F.five
  have d:=rel F.four
  rw [r5,e5] at a
  rw [r4,e4] at d
  exact ⟨ratio_of_charge ok.r5live ok.first a,ratio_of_charge ok.r4live ok.second d⟩

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
