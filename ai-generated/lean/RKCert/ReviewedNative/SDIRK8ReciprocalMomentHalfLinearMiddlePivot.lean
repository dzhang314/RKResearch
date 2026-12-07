module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentIntegralPencil
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfLinearResidueReads
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentPolynomialJet
import Mathlib.Tactic.Ring

@[expose] public section

/-! The integral half-linear pivot pays a live fourth right moment,
an integral unit lambda, all vanishing bottom-right reads, and the
actual physical front/middle clock equation after cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open Head4

variable {K : Type*} [Field K]

theorem integral_front_after_zero (T : ValuationSubring K) (x : T) (c4 c5 edge : K)
    (P : IntegralPencil T x c4 c5 edge)
    (live : IsLocalRing.residue T (strictSlot x (readPair P.l0 P.r0))≠0)
    (zero : strictSlot x (readPair P.l0 P.r1)=0) :
    (x:K)*c4*((readPair P.l0 P.r1).n:K)=((readPair P.l0 P.r1).c:K) := by
  let p:=readPair P.l0 P.r0
  let q:=readPair P.l0 P.r1
  have pivotK : strictSlot (x:K) (p.map T.subtype)≠0:=by
    change strictSlot (T.subtype x) (p.map T.subtype) ≠ 0
    rw [←map_strictSlot T.subtype x p]
    exact coe_ne_zero_of_residue_ne T (strictSlot x p) live
  have zeroK : strictSlot (x:K) (q.map T.subtype)=0:=by
    change strictSlot (T.subtype x) (q.map T.subtype) = 0
    rw [←map_strictSlot T.subtype x q,zero,map_zero]
  have fit : (x:K)*c4*crossDen (p.map T.subtype) (q.map T.subtype)=
      crossNum (x:K) (p.map T.subtype) (q.map T.subtype):=by
    have e:=P.scaled_clocks.1
    change (x:K)*c4*T.subtype (crossDen p q)=T.subtype (crossNum x p q) at e
    rw [map_crossDen,map_crossNum] at e
    exact e
  exact scaled_clock_after_pivot (x:K) c4 (p.map T.subtype) (q.map T.subtype) pivotK zeroK fit

theorem half_linear_rear_clock (T : ValuationSubring K) (x : T) (c4 c5 edge : K)
    (P : IntegralPencil T x c4 c5 edge)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (l0 : P.l0.map (IsLocalRing.residue T)=e0)
    (l1 : P.l1.map (IsLocalRing.residue T)=e1)
    (r0 : P.r0.map (IsLocalRing.residue T)=e0) :
    ∃ A5 : T, (A5:K)=(x:K)*c5 ∧ IsLocalRing.residue T A5= -1 := by
  let ρ:=IsLocalRing.residue T
  let den:=crossDen (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  let num:=crossNum x (readPair P.l0 P.r0) (readPair P.l1 P.r0)
  have d0 : ρ den=135475200:=by
    unfold den
    rw [map_crossDen,map_readPair,map_readPair,l0,l1,r0]
    exact (half_linear_rear_cross (R:=IsLocalRing.ResidueField T)).1
  have n0 : ρ num= -135475200:=by
    unfold num
    rw [map_crossNum,map_readPair,map_readPair,small,l0,l1,r0]
    exact (half_linear_rear_cross (R:=IsLocalRing.ResidueField T)).2
  have live : ρ den≠0:=by rw [d0];exact half_linear_rear_scalar_ne hp
  let A5:=unitQuotient T num den live
  have v : (A5:K)=(x:K)*c5:=by
    rw [show (A5:K)=(num:K)/(den:K) from coe_unitQuotient T num den live]
    exact (div_eq_iff (coe_ne_zero_of_residue_ne T den live)).2 P.scaled_clocks.2.symm
  have r : ρ A5= -1:=by
    rw [show ρ A5=ρ num/ρ den from residue_unitQuotient T num den live,n0,d0]
    apply (div_eq_iff (half_linear_rear_scalar_ne hp)).2
    ring
  exact ⟨A5,v,r⟩

theorem half_linear_pivot_data (T : ValuationSubring K) (x : T) (c4 c5 edge : K)
    (P : IntegralPencil T x c4 c5 edge) (R : IsLocalRing.ResidueField T)
    (nx : (x:K)≠0) (small : IsLocalRing.residue T x=0)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (right : 5*R=3)
    (l0 : P.l0.map (IsLocalRing.residue T)=e0)
    (l1 : P.l1.map (IsLocalRing.residue T)=e1)
    (r0 : P.r0.map (IsLocalRing.residue T)=e0)
    (r1 : P.r1.map (IsLocalRing.residue T)=halfLinearRightResidue R) :
    ∃ (lam : T) (Q : Head4 T), IsUnit lam ∧ IsLocalRing.residue T (Q.eval 3)≠0 ∧
      (readPair (Head4.comb 1 P.l1 (-lam) P.l0) Q).m=0 ∧
      (readPair (Head4.comb 1 P.l1 (-lam) P.l0) Q).n=0 ∧
      (readPair (Head4.comb 1 P.l1 (-lam) P.l0) Q).c=0 ∧
      (readPair P.l0 Q).m=x*(readPair P.l0 Q).n ∧
      (x:K)*c4*((readPair P.l0 Q).n:K)=((readPair P.l0 Q).c:K) := by
  let ρ:=IsLocalRing.residue T
  have reads:=half_linear_strict_reads R
  have h00 : ρ (strictSlot x (readPair P.l0 P.r0))= -40320:=by
    rw [map_strictSlot,map_readPair,small,l0,r0]
    exact reads.1
  have h10 : ρ (strictSlot x (readPair P.l1 P.r0))= -20160:=by
    rw [map_strictSlot,map_readPair,small,l1,r0]
    exact reads.2.1
  have h01 : ρ (strictSlot x (readPair P.l0 P.r1))= -(20160*R-10080):=by
    rw [map_strictSlot,map_readPair,small,l0,r1]
    exact reads.2.2
  have live : ρ (strictSlot x (readPair P.l0 P.r0))≠0:=by
    rw [h00]
    exact neg_ne_zero.mpr (residue_mass_ne hp)
  obtain ⟨lam,k,lf,rf,_lr,_kr⟩:=P.pivot_coefficients live
  have lfit:=congrArg ρ lf
  have rfit:=congrArg ρ rf
  rw [map_mul,h10,h00] at lfit
  rw [map_mul,h01,h00] at rfit
  obtain ⟨ll,kk,qmoment⟩:=half_linear_pivot_residues R (ρ lam) (ρ k) hp right lfit rfit
  have lu : IsUnit lam:=by
    apply residue_ne_isUnit T
    intro z
    rw [z,mul_zero] at ll
    exact zero_ne_one ll
  let Q:=Head4.comb 1 P.r1 (-k) P.r0
  have qm : Q.map ρ=Head4.comb 1 (halfLinearRightResidue R) (-(ρ k)) e0:=by
    simp only [Q,Head4.map_comb,map_one,map_neg]
    rw [r1,r0]
  have q3 : 5*ρ (Q.eval 3)= -12:=by
    rw [Head4.map_eval,qm]
    exact qmoment
  have qlive:=half_linear_fourth_moment_ne hp (ρ (Q.eval 3)) q3
  have nxT : x≠0:=by intro z;exact nx (by rw [z];rfl)
  have hnonzero : strictSlot x (readPair P.l0 P.r0)≠0:=by
    intro z
    exact live (by rw [z,map_zero])
  have g:=rank_one_pivot_eliminate x lam k P.l0 P.l1 P.r0 P.r1 nxT (P.gate nx) hnonzero lf rf
  dsimp only at g
  obtain ⟨_zl,zr,_zs,m0,n0,c0,base⟩:=g
  let Pq:=P.rightRebase 1 0 (-k) 1
  have er0 : Pq.r0=P.r0:=by
    apply Head4.eq_fields
    all_goals simp [Pq,IntegralPencil.rightRebase,Head4.comb]
  have er1 : Pq.r1=Q:=by
    apply Head4.eq_fields
    all_goals simp [Pq,IntegralPencil.rightRebase,Q,Head4.comb]
    all_goals ring
  have liveq : ρ (strictSlot x (readPair Pq.l0 Pq.r0))≠0:=by
    rw [er0]
    exact live
  have zeroq : strictSlot x (readPair Pq.l0 Pq.r1)=0:=by
    rw [er1]
    exact zr
  have front:=integral_front_after_zero T x c4 c5 edge Pq liveq zeroq
  rw [er1] at front
  exact ⟨lam,Q,lu,qlive,m0,n0,c0,base,front⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
