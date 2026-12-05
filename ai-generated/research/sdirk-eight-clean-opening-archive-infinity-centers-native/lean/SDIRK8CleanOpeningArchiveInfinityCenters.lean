module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityResidue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveInfinityValuation

@[expose] public section

/-! The actual nonintegral-diagonal branch has three possible
residue centers. The original opposite opening is not forced to
equal a center; the exact small reciprocal remains an argument
of the normalized physical clock equation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
open Polynomial
open SmallProjectiveCubicCut RegularClock RegularClock.KroneckerSource CubicReads DelayedRatio

variable {K : Type*} [Field K]

theorem infinity_integral_root_centers (T : ValuationSubring K)
    (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (x u v : T) (small : IsLocalRing.residue T x=0)
    (orientation : IsLocalRing.residue T u=559)
    (root : (archiveInfinityS x u).eval v=0) :
    IsLocalRing.residue T v=0 ∨ IsLocalRing.residue T v=1 ∨
      2*IsLocalRing.residue T v=1 := by
  let ρ:=IsLocalRing.residue T
  have reduce : (archiveInfinityS (0:IsLocalRing.ResidueField T) 559).eval (ρ v)=0 := by
    have z:=congrArg ρ root
    rw [←eval_map_apply,archive_infinity_S_map,small,orientation,map_zero] at z
    exact z
  exact archive_infinity_residue_center j (ρ v) reduce

/-- The first-opening algebraic relation holds in the actual
valuation subring, not merely after reduction. -/
theorem first_opening_quadratic_lift (T : ValuationSubring K) (u : T)
    (clean : beta (u:K)=0) : u^2=1+2*u := by
  change 1+2*(u:K)-(u:K)^2=0 at clean
  have eq : (u:K)^2=1+2*(u:K) := (sub_eq_zero.mp clean).symm
  have inj : Function.Injective T.subtype := fun a b h=>Subtype.ext h
  apply inj
  simpa only [map_pow,map_add,map_one,map_mul,map_ofNat,ValuationSubring.coe_subtype] using eq

variable [CharZero K]
variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Retain the actual small reciprocal, the original integral
opposite opening, the exact normalized clock equation and the
three residue alternatives on the nonintegral-diagonal branch. -/
theorem actual_archive_infinity_centers
    (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i, i≠F.spine.node 0 → D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (j : ZMod 1031→+*IsLocalRing.ResidueField T)
    (u : T) (opening : (u:K)=F.t/g)
    (orientation : IsLocalRing.residue T u=559)
    (diagonal_not_mem : g∉T) :
    u^2=1+2*u ∧
    ∃ x v : T, (x:K)=g⁻¹ ∧ IsLocalRing.residue T x=0 ∧
      (v:K)=F.u/g ∧ (archiveInfinityS x u).eval v=0 ∧
      (IsLocalRing.residue T v=0 ∨ IsLocalRing.residue T v=1 ∨
        2*IsLocalRing.residue T v=1) := by
  have uclean : beta (u:K)=0 := by rw [opening]; exact clean
  refine ⟨first_opening_quadratic_lift T u uclean,?_⟩
  obtain ⟨x,recip,small,mem⟩:=actual_archive_opposite_mem_of_diagonal_not_mem
    F o lo ng hd clean sourceOnly opposite T j u opening orientation diagonal_not_mem
  let v : T:=⟨F.u/g,mem⟩
  have inv : T.subtype x*g=1 := by
    change (x:K)*g=1
    rw [recip,inv_mul_cancel₀ ng]
  have guard:=(actual_archive_parameter_minors F o lo ng hd clean sourceOnly opposite).1
  have sr:=actual_archive_tensor_zero F o lo ng hd guard
  have rootK : (archiveInfinityS x u).eval₂ T.subtype (F.u/g)=0 := by
    rw [archive_infinity_S_eval₂ T.subtype x u g (F.u/g) inv]
    change (x:K)^42*tensorValue g ((u:K)+F.u/g) ((u:K)*(F.u/g)) SymmetricSource.coefficients=0
    rw [opening,sr,mul_zero]
  have rootT : (archiveInfinityS x u).eval v=0 := by
    have inj : Function.Injective T.subtype := fun a b h=>Subtype.ext h
    apply inj
    rw [map_zero T.subtype,←eval₂_at_apply]
    exact rootK
  exact ⟨x,v,recip,small,rfl,rootT,
    infinity_integral_root_centers T j x u v small orientation rootT⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.LeadingLHSection
