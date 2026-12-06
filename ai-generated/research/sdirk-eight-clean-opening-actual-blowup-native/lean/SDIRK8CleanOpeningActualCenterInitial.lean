module

public import RKCert.ReviewedNative.ValuationBivariateInitialForm
public import RKCert.ReviewedNative.SDIRK8CleanOpeningActualCenterRatio
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD

@[expose] public section

/-! The integral chart coordinate of the actual opposite opening
is a root of the precise finite residue polynomial, not an
arbitrary element of the residue field or its extension. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock
open Polynomial
open scoped BigOperators
open RKResearch.Certified.ValuationBivariateWeightedCenter

noncomputable def chartInitial (k : InfinityChart) : (ZMod 1031)[X] :=
  ∑j∈Finset.range (k.degree+1),C (k.residueBoundary.getD j 0)*X^j

variable {K : Type*} [Field K]

theorem actual_chart_initial_root (T : ValuationSubring K)
    (f : Sqrt2Section.Base→+*T) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (reduce : (IsLocalRing.residue T).comp f=j.comp Sqrt2Section.residue)
    (x v w : T) (k : InfinityChart) (nx : x≠0)
    (small : IsLocalRing.residue T x=0)
    (factor : (k.scale:T)*v-(k.center:T)=w*x)
    (root : (archiveInfinityS x (f Sqrt2Section.firstOpening)).eval v=0) :
    (chartInitial k).eval₂ j (IsLocalRing.residue T w)=0 := by
  let ρ:=IsLocalRing.residue T
  let P : (T[X])[X]:=archiveInfinityCenterPoly (f Sqrt2Section.firstOpening) k.center k.scale
  let y : T:=(k.scale:T)*v-(k.center:T)
  have lower (r a : ℕ) (low : r+a<k.degree) : ((P.coeff r).coeff a)=0 :=
    actual_chart_lower f k r a low
  have rooted : (P.eval (C x)).eval y=0 := by
    change ((archiveInfinityCenterPoly (f Sqrt2Section.firstOpening) k.center k.scale).eval (C x)).eval
      ((k.scale:T)*v-(k.center:T))=0
    rw [archive_infinity_center_eval,root,mul_zero]
  have raw:=blowup_initial_residue_zero T P x y w k.degree nx small factor lower rooted
  have read (r : ℕ) (hr : r≤k.degree) :
      ρ ((P.coeff (k.degree-r)).coeff r)=j (k.residueBoundary.getD r 0) := by
    have a : ((P.coeff (k.degree-r)).coeff r)=f (k.boundary.getD r 0) :=
      actual_chart_boundary f k r hr
    rw [a]
    have red : ρ (f (k.boundary.getD r 0))=
        j (Sqrt2Section.residue (k.boundary.getD r 0)) := by
      change (ρ.comp f) (k.boundary.getD r 0)=_
      rw [reduce,RingHom.comp_apply]
    rw [red]
    have h:=List.getD_map (l:=k.boundary) (d:=0) (n:=r) Sqrt2Section.residue
    have z : Sqrt2Section.residue (0:Sqrt2Section.Base)=0 := map_zero _
    rw [z,InfinityChart.boundary_residue_read] at h
    rw [←h]
  have sum :
      (∑i∈Finset.range (k.degree+1),ρ ((P.coeff i).coeff (k.degree-i))*(ρ w)^(k.degree-i))=
        ∑i∈Finset.range (k.degree+1),j (k.residueBoundary.getD i 0)*(ρ w)^i := by
    calc
      _=(∑i∈Finset.range (k.degree+1),j (k.residueBoundary.getD (k.degree-i) 0)*(ρ w)^(k.degree-i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have le : i≤k.degree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have e:=read (k.degree-i) (Nat.sub_le _ _)
        have index : k.degree-(k.degree-i)=i := by omega
        rw [index] at e
        rw [e]
      _=_ := by
        simpa only [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun i=>j (k.residueBoundary.getD i 0)*(ρ w)^i) (k.degree+1)
  rw [sum] at raw
  unfold chartInitial
  rw [eval₂_finsetSum]
  simp only [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  exact raw

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LightClock

namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio
open Sqrt2Section LightClock

variable {K : Type*} [Field K] [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- A nonintegral diagonal has an actual normalized chart root
whose residue solves one of three specified polynomials. Still
conditional; an independent physical incidence is needed to
exclude the residue root. -/
theorem actual_clean_oriented_center_initial_roots
    (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) :
    ∃ (T : ValuationSubring K) (i : Base→+*T)
      (j : ZMod 1031→+*IsLocalRing.ResidueField T),
      CharP (IsLocalRing.ResidueField T) 1031 ∧
      Function.Injective (T.subtype.comp i) ∧
      (T.subtype.comp i) firstOpening=F.t/g ∧
      (IsLocalRing.residue T).comp i=j.comp residue ∧
      IsLocalRing.residue T (i firstOpening)=(559:IsLocalRing.ResidueField T) ∧
      (g∉T → ∃ (x v w : T) (k : InfinityChart),
        (x:K)=g⁻¹ ∧ IsLocalRing.residue T x=0 ∧ (v:K)=F.u/g ∧
        (archiveInfinityS x (i firstOpening)).eval v=0 ∧
        (k.scale:T)*v-(k.center:T)=w*x ∧
        (chartInitial k).eval₂ j (IsLocalRing.residue T w)=0) := by
  obtain ⟨T,i,j,char,inj,op,reduce,orientation,branch⟩ :=
    actual_clean_oriented_center_ratios F o lo ng hd clean
  refine ⟨T,i,j,char,inj,op,reduce,orientation,?_⟩
  intro nonintegral
  obtain ⟨x,v,w,k,recip,small,opp,root,_,factor⟩:=branch nonintegral
  have nx : x≠0 := by
    intro zero
    have e : (x:K)=0 := congrArg (fun z : T=>(z:K)) zero
    rw [recip] at e
    exact inv_ne_zero ng e
  exact ⟨x,v,w,k,recip,small,opp,root,factor,
    actual_chart_initial_root T i j reduce x v w k nx small factor root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
