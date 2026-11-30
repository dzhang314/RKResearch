module
public import SDIRKSevenAnchoredCardinalJoin
public import SDIRKSevenMixedMinorGuard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Original all-distinct mixed HasOrder results conditional on one finite gate -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Polynomial
open RKResearch.Certified.SDIRKSeven.Anchored
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def mixedCenterT (z v : K) : K := causalT z zeroCausalCoeffs (arithmeticCoeffs v)

def spectralCenterLeft (z v : K) : K :=
  z*causalL z zeroCausalCoeffs (arithmeticCoeffs v)/mixedCenterT z v

def spectralCenterRight (z v : K) : K :=
  z*causalM z zeroCausalCoeffs (arithmeticCoeffs v)/mixedCenterT z v

def SpectralAnchorGate (z v : K) : Prop :=
  mixedCenterT z v≠0 ∧
    AnchoredFiniteGate z v (spectralCenterLeft z v) (spectralCenterRight z v) (fixedRear z v)

/-- Only this exact finite certificate remains between the entire native
original-tableau joins and a nonexceptional all-distinct impossibility. -/
def AtomicMixedCertificate (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ z v : K, mixedFactor30 z=0 → v=mixedFiberNum z/mixedFiberDen z →
    SpectralAnchorGate z v

omit [CharZero K] in
private theorem chart_from_slots {x : Fin 8→K} (u a c : K) (r : Fin 3→K)
    (x0 : x 0=1) (x1 : x 1=1+u) (x2 : x 2=3-u) (x3 : x 3=a)
    (xz : x 4=c) (xr : ∀ i : Fin 3,x (anchorReadSite i)=r i) :
    x=anchorChart u a c r := by
  funext i
  refine Fin.addCases (m:=4) (n:=4) ?_ ?_ i
  · intro j
    rw [anchorChart,Fin.append_left]
    fin_cases j
    exacts [x0,x1,x2,x3]
  · intro j
    rw [anchorChart_fixed]
    exact Fin.cases xz xr j

private theorem readSite_rear (i : Fin 3) : anchorReadSite i=rearStage i.rev := by
  fin_cases i <;> decide

private theorem readSite_front (i : Fin 3) : (anchorReadSite i).rev=frontStage i.rev := by
  fin_cases i <;> decide

omit [CharZero K] in
private theorem fixedRear_clock (z v : K) (i : Fin 3) :
    fixedRear z v i=z-(1+(i.rev.val:K)*v) := by
  fin_cases i <;> norm_num [fixedRear,Fin.rev] <;> ring

omit [CharZero K] in
private theorem t_eq_kappa (u : K) : anchorPairOffset u=arithmeticKappa u := by
  unfold anchorPairOffset arithmeticKappa
  ring

omit [CharZero K] in
private theorem cardinal_equiv (e : Fin 8≃Fin 8) (x : Fin 8→K) (i : Fin 8) :
    cardinalPoly (x∘e) i=cardinalPoly x (e i) := by
  have all : Lagrange.nodal Finset.univ (x∘e)=Lagrange.nodal Finset.univ x := by
    simp only [Lagrange.nodal_eq,Function.comp_apply]
    exact e.prod_comp (fun j => X-C (x j))
  apply mul_left_cancel₀ (X_sub_C_ne_zero (x (e i)))
  unfold cardinalPoly
  exact (Lagrange.nodal_eq_mul_nodal_erase (v:=x∘e) (Finset.mem_univ i)).symm.trans
    (all.trans (Lagrange.nodal_eq_mul_nodal_erase (v:=x) (Finset.mem_univ (e i))))

omit [CharZero K] in
private theorem cardDen_equiv (e : Fin 8≃Fin 8) (x : Fin 8→K) (i : Fin 8) :
    cardinalDen (x∘e) i=cardinalDen x (e i) := by
  unfold cardinalDen
  rw [cardinal_equiv]
  rfl

variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8→K} {γ : K}

set_option maxHeartbeats 7000000 in
/-- No original Z/A with eight distinct labels, except the two stated
exceptional strides, once the stated finite spectral gate is provided. -/
theorem no_actual_ZA_of_anchor_certificate
    (certificate : AtomicMixedCertificate K)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : A 2 1=0) (hr : rearNearTap γ A b≠0)
    (h1 : rearFirstGap γ A≠1) (h2 : rearFirstGap γ A≠2)
    (distinct : Function.Injective (literalModelClock false γ⁻¹ A)) : False := by
  let z := γ⁻¹
  let u := frontFirstGap γ A
  let v := rearFirstGap γ A
  let x := literalModelClock false z A
  let a := clock z A 3
  let c := clock z A 4
  let r := fixedRear z v
  let g := literalModelSeed (z^2) A
  let σ := z^2*SDIRKSix.seed A 7
  have g7 := (terminal_seed_formula ho ha hd hγ).1 vis
  have b5 := actual_rear_weight_live_of_seed ho ha hd hγ g7
  have hD := distinct_nodes_of_literalClock false z distinct
  have kkF := actual_front_kappa_nonzero_of_distinct ho ha hd hγ vis hD
  have kkR := actual_rear_kappa_nonzero_of_distinct ho ha hd hγ hD
  have proj := actual_ZA_degree30_projection ho ha hd hγ hf b5 hr h1 h2
  have cert := certificate z v proj.spectral proj.spacing_exact
  have cc := actual_ZA_anchored_contacts ho ha hd hγ hf vis hr
  have centers := anchored_center_reads cc cert.1
  have fin : AnchoredFiniteGate z v a c r := by
    have aa : a=spectralCenterLeft z v := centers.1
    have ac : c=spectralCenterRight z v := centers.2
    rw [aa,ac]
    exact cert.2
  obtain ⟨x0,x1,x2,g0,g1,g2⟩ := actual_literal_zero_front ho ha hd hγ hf
  obtain ⟨_,_,_,ar⟩ := actual_literal_arithmetic_rear ho ha hd hγ vis hr
  have rclock (i : Fin 3) : x (anchorReadSite i)=r i := by
    have y := (ar i.rev).1
    change literalModelClock true γ⁻¹ A (rearStage i.rev)=1+(i.rev.val:K)*v at y
    rw [←readSite_rear,literalModelClock_rear] at y
    change z-clock z A (anchorReadSite i)=1+(i.rev.val:K)*v at y
    change literalModelClock false z A (anchorReadSite i)=fixedRear z v i
    rw [literalModelClock_front,fixedRear_clock]
    linear_combination -y
  have xeq : x=anchorChart u a c r := chart_from_slots u a c r x0 x1 x2
    (literalModelClock_front z A 3) (literalModelClock_front z A 4) rclock
  have yclock (i : Fin 3) : literalModelClock true z A (rearStage i.rev)=z-r i := by
    rw [←readSite_rear,literalModelClock_rear,←literalModelClock_front]
    change z-x (anchorReadSite i)=z-r i
    rw [rclock]
  have gr (i : Fin 3) : g (anchorReadSite i)=σ*anchorK z v (r i) := by
    have e := (ar i.rev).2
    change literalModelSeed (SDIRKSix.seed A 7)⁻¹ A (rearStage i.rev)=_ at e
    rw [yclock] at e
    change literalModelSeed (z^2) A (anchorReadSite i)=(z^2*SDIRKSix.seed A 7)*anchorK z v (r i)
    rw [←literal_seed_ratio_ZA z g7,readSite_rear,e]
    rfl
  have dg (i : Fin 3) : anchorG z v (r i)+anchorE z v (r i)*anchorK z v (r i)=0 := by
    have e := actual_rear_arithmetic_fourth_bank_zero ho ha hd hγ vis hr kkR i.rev
    change arithAdvanceRead v (literalModelClock true z A (rearStage i.rev))+
      arithFourthAffine v (literalModelClock true z A (rearStage i.rev))*
        (arithmeticH v (literalModelClock true z A (rearStage i.rev))/arithmeticH v 1)=0 at e
    rwa [yclock] at e
  obtain ⟨hs,lam,p,hp,hB,hP,cut⟩ := actual_ZA_cardinal_fourth ho ha hd hγ vis hr distinct
  have hc : anchorE z v c*p.eval c+σ*anchorG z v c*
      (uniformMean z (cardinalPoly x 4)+lam)=0 := by
    change arithFourthAffine v (literalModelClock true z A 4)*p.eval (x 4)+
      σ*arithAdvanceRead v (literalModelClock true z A 4)*
        (uniformMean z (cardinalPoly x 4)+lam)=0 at cut
    have xc : x 4=c := literalModelClock_front z A 4
    rw [literalModelClock_rear,xc] at cut
    exact cut
  change (∀ i,b i*cardinalDen x i=uniformMean z (cardinalPoly x i)+lam) at hB
  change (∀ i,p.eval (x i)=(b i*g i)*cardinalDen x i) at hP
  rw [xeq] at hB hP hc
  have d0 : Function.Injective (anchorChart u a c r) := xeq ▸ distinct
  exact no_literal_anchor_of_finite z v u a c σ lam r b g p hp
    (t_eq_kappa u ▸ kkF) hs d0 cc
    (by simpa only [literal_scaled_seed_eq] using g0)
    (by simpa only [literal_scaled_seed_eq,g,z,u,anchorPairOffset] using g1)
    (by simpa only [literal_scaled_seed_eq,g,z,u,anchorPairOffset] using g2)
    gr dg hB hP hc fin

set_option maxHeartbeats 7000000 in
/-- No reversed order assumption: the A/Z case uses scalar reindexing of
cardinal data and the genuinely paid original forward fourth cut. -/
theorem no_actual_AZ_of_anchor_certificate
    (certificate : AtomicMixedCertificate K)
    (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (hγ : γ≠0) (vis : weightedSeed A b≠0) (hf : frontNearTap γ A≠0) (hr : A 6 5=0)
    (h1 : frontFirstGap γ A≠1) (h2 : frontFirstGap γ A≠2)
    (distinct : Function.Injective (literalModelClock true γ⁻¹ A)) : False := by
  let z := γ⁻¹
  let u := rearFirstGap γ A
  let v := frontFirstGap γ A
  let orig := literalModelClock true z A
  let perm := (Fin.revPerm : Fin 8≃Fin 8)
  let x := orig∘perm
  let a := orig 4
  let c := orig 3
  let r := fixedRear z v
  let gO := literalModelSeed (SDIRKSix.seed A 7)⁻¹ A
  let g := gO∘perm
  let β := b∘perm
  let σ := (SDIRKSix.seed A 7)⁻¹*γ^2
  have hD := distinct_nodes_of_literalClock true z distinct
  have kkF := actual_front_kappa_nonzero_of_distinct ho ha hd hγ vis hD
  have kkR := actual_rear_kappa_nonzero_of_distinct ho ha hd hγ hD
  have proj := actual_AZ_degree30_projection ho ha hd hγ hf hr h1 h2
  have cert := certificate z v proj.spectral proj.spacing_exact
  have cc := actual_AZ_anchored_contacts ho ha hd hγ hf hr
  have centers := anchored_center_reads cc cert.1
  have fin : AnchoredFiniteGate z v a c r := by
    have aa : a=spectralCenterLeft z v := centers.1
    have ac : c=spectralCenterRight z v := centers.2
    rw [aa,ac]
    exact cert.2
  obtain ⟨x0,x1,x2,g0,g1,g2⟩ := actual_literal_zero_rear ho ha hd hγ vis hr
  obtain ⟨_,_,ar⟩ := actual_literal_arithmetic_front ho ha hd hγ hf
  have rclock (i : Fin 3) : x (anchorReadSite i)=r i := by
    change literalModelClock true z A (anchorReadSite i).rev=fixedRear z v i
    have y := (ar i.rev).1
    change literalModelClock false z A (frontStage i.rev)=1+(i.rev.val:K)*v at y
    rw [readSite_front,literalModelClock_rear,←literalModelClock_front,y,fixedRear_clock]
  have xeq : x=anchorChart u a c r := chart_from_slots u a c r x0 x1 x2 rfl rfl rclock
  have yclock (i : Fin 3) : clock z A (frontStage i.rev)=z-r i := by
    have e := rclock i
    change literalModelClock true z A (anchorReadSite i).rev=r i at e
    rw [readSite_front,literalModelClock_rear] at e
    linear_combination -e
  have gr (i : Fin 3) : g (anchorReadSite i)=σ*anchorK z v (r i) := by
    have e := (ar i.rev).2
    rw [literalModelClock_front,yclock] at e
    change literalModelSeed (SDIRKSix.seed A 7)⁻¹ A (anchorReadSite i).rev=_
    rw [readSite_front,←literal_seed_ratio_AZ hγ,e]
    rfl
  have dg (i : Fin 3) : anchorG z v (r i)+anchorE z v (r i)*anchorK z v (r i)=0 := by
    have e := actual_front_arithmetic_fourth_bank_zero ho ha hd hγ hf kkF i.rev
    change arithAdvanceRead v (clock z A (frontStage i.rev))+
      arithFourthAffine v (clock z A (frontStage i.rev))*
        (arithmeticH v (clock z A (frontStage i.rev))/arithmeticH v 1)=0 at e
    rwa [yclock] at e
  obtain ⟨hs,lam,p,hp,hB,hP,cut⟩ := actual_AZ_cardinal_fourth ho ha hd hγ vis hf distinct
  have mass (i) : β i*cardinalDen x i=uniformMean z (cardinalPoly x i)+lam := by
    unfold x β
    rw [cardDen_equiv,cardinal_equiv]
    exact hB (perm i)
  have seedMass (i) : p.eval (x i)=(β i*g i)*cardinalDen x i := by
    unfold x β g
    rw [cardDen_equiv]
    exact hP (perm i)
  have seam : anchorE z v c*p.eval c+σ*anchorG z v c*
      (uniformMean z (cardinalPoly x 4)+lam)=0 := by
    have oy : clock z A 3=z-c := by
      unfold c orig
      rw [literalModelClock_rear]
      ring
    unfold x
    rw [cardinal_equiv]
    change arithFourthAffine v (clock z A 3)*p.eval c+
      σ*arithAdvanceRead v (clock z A 3)*(uniformMean z (cardinalPoly orig 3)+lam)=0 at cut
    rw [oy] at cut
    exact cut
  rw [xeq] at mass seedMass seam
  have d0 : Function.Injective (anchorChart u a c r) := xeq ▸ (distinct.comp perm.injective)
  exact no_literal_anchor_of_finite z v u a c σ lam r β g p hp
    (t_eq_kappa u ▸ kkR) hs d0 cc g0 g1 g2 gr dg mass seedMass seam fin

#print axioms no_actual_ZA_of_anchor_certificate
#print axioms no_actual_AZ_of_anchor_certificate

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
